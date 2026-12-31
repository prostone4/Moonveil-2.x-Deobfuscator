// by prostone

use crate::common::py::Int128;
use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::loading::loader::Sample;
use crate::syntax::ast::*;
use crate::vm::runtime::{deser, run_luau, LuauCoproc, SerVal, SERIALIZE_LUA};
use crate::vm::value::{HFunc, HTable, PyKey, Value};

pub type Objs = HashMap<u64, Value>;

pub struct Roots {
    pub obj: Value,
    pub handler: Value,
    pub args: Value,
    pub stack: Value,
    pub htable: Option<Value>,
    pub coproc: Option<LuauCoproc>,
}

pub fn factory_kind(el: &Node) -> Option<usize> {
    let f = {
        let k = el.k();
        match &*k {
            Kind::Function(f) => f.clone(),
            _ => return None,
        }
    };
    if f.body.len() != 1 {
        return None;
    }
    let ret = f.body[0].clone();
    let exprs = {
        let k = ret.k();
        match &*k {
            Kind::Return { exprs } => exprs.to_vec(),
            _ => return None,
        }
    };
    if exprs.len() != 1 {
        return None;
    }
    let out = {
        let k = exprs[0].k();
        match &*k {
            Kind::Function(inner) => Some(inner.params.len()),
            _ => None,
        }
    };
    out
}

fn body_last_expr(f: &FuncExpr) -> Option<Node> {
    let last = f.body.last()?;
    let k = last.k();
    match &*k {
        Kind::Return { exprs } if exprs.len() == 1 => Some(exprs[0].clone()),
        _ => None,
    }
}

pub fn is_new_vm(sample: &Sample) -> bool {
    let kinds: Vec<Option<usize>> = sample.elements.iter().map(factory_kind).collect();
    let ge8 = kinds
        .iter()
        .filter(|k| k.map(|n| n >= 8).unwrap_or(false))
        .count();
    let seven = kinds.iter().filter(|k| **k == Some(7)).count();
    if ge8 <= seven {
        return false;
    }
    let ent = match sample.fields.get(&sample.entry) {
        Some(e) => e.clone(),
        None => return false,
    };
    let main = match sample.fields.get(&sample.main_name) {
        Some(e) => e.clone(),
        None => return false,
    };
    let ent_f = {
        let k = ent.k();
        match &*k {
            Kind::Function(f) => f.clone(),
            _ => return false,
        }
    };
    let ret = match body_last_expr(&ent_f) {
        Some(r) => r,
        None => return false,
    };
    let ok_ret = {
        let k = ret.k();
        match &*k {
            Kind::Call { func, .. } => {
                let fk = func.k();
                matches!(&*fk, Kind::Method { .. })
            }
            _ => false,
        }
    };
    if !ok_ret {
        return false;
    }
    let main_f = {
        let k = main.k();
        match &*k {
            Kind::Function(f) => f.clone(),
            _ => return false,
        }
    };
    let m = match body_last_expr(&main_f) {
        Some(m) => m,
        None => return false,
    };
    let out = {
        let k = m.k();
        match &*k {
            Kind::Call { func, .. } => {
                let fk = func.k();
                matches!(&*fk, Kind::Method { .. } | Kind::Index { .. })
            }
            _ => false,
        }
    };
    out
}

pub fn instrument_assignments(func: &Node) {
    let nodes = walk(func);
    for n in nodes {
        let mut k = n.km();
        if let Kind::Assign { targets, exprs } = &mut *k {
            if targets.len() == exprs.len() {
                let exprs = Rc::make_mut(exprs);
                for i in 0..targets.len() {
                    let idx = match &*targets[i].k() {
                        Kind::Index { obj, key } => Some((obj.clone(), key.clone())),
                        _ => None,
                    };
                    if let Some((obj, key)) = idx {
                        let new = Call(
                            Name("__mvchk", None),
                            vec![fresh_copy(&obj), fresh_copy(&key), exprs[i].clone()],
                        );
                        exprs[i] = new;
                    }
                }
            }
        }
    }
}

pub fn build_dump_harness(sample: &Sample, loop_elem: Option<i64>) -> String {
    let newvm = loop_elem.is_none() && is_new_vm(sample);
    let mut handler_idx: Vec<i64> = Vec::new();
    let mut factory_idx: Vec<i64> = Vec::new();
    let mut fields: Vec<Field> = Vec::new();
    let mut i: i64 = 0;
    let src_fields = {
        let tk = sample.table.k();
        match &*tk {
            Kind::Table(f) => f.to_vec(),
            _ => Vec::new(),
        }
    };
    for field in &src_fields {
        let Field(kind, k, v) = field;
        let mut v = v.clone();
        if *kind == FieldKind::Pos {
            i += 1;
            let fk = factory_kind(&v);
            if let Some(n) = fk {
                factory_idx.push(i);
                if (n == 7 && loop_elem.is_none()) || Some(i) == loop_elem || (newvm && n >= 8) {
                    handler_idx.push(i);
                }
            }
            let is_function = matches!(&*v.k(), Kind::Function(_));
            if is_function && fk != Some(7) {
                v = fresh_copy(&v);
                instrument_assignments(&v);
            }
        } else if matches!(&*v.k(), Kind::Function(_)) {
            v = fresh_copy(&v);
            instrument_assignments(&v);
        }
        fields.push(Field(*kind, k.clone(), v));
    }
    if loop_elem.is_none() && handler_idx.len() < 3 {
        let mut fused = Vec::new();
        let mut i = 0;
        for field in &src_fields {
            if field.0 == FieldKind::Pos {
                i += 1;
                if let Some(n) = factory_kind(&field.2) {
                    if n >= 8 {
                        fused.push(i);
                    }
                }
            }
        }
        if fused.len() >= 3 {
            handler_idx = fused;
        }
    }
    let tbl = Table(fields);
    let mut code = String::new();
    code.push_str(SERIALIZE_LUA);
    code.push_str(PART1);
    code.push_str(&format!(
        "local __MONO = {}\nlocal __NEWVM = {}\n",
        if loop_elem.is_some() { "true" } else { "false" },
        if newvm { "true" } else { "false" }
    ));
    code.push_str(PART2);
    code.push_str("local __T = ");
    code.push_str(&expr_to_source(&tbl));
    code.push('\n');
    code.push_str(&format!(
        "local __HANDLER = {{{}}}\n",
        handler_idx
            .iter()
            .map(|i| format!("[{}] = true", i))
            .collect::<Vec<_>>()
            .join(", ")
    ));
    code.push_str(&format!(
        "local __FACT = {{{}}}\n",
        factory_idx
            .iter()
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    ));
    code.push_str(PART3);
    code.push_str(&sample.object_code());
    code.push_str(&format!(
        "local __ok, __err = pcall(__O[{}], __O)\n",
        quote_string(&sample.entry)
    ));
    code.push_str(DUMP_LUA);
    code.push_str(PART4);
    code
}

const PART1: &str = r#"
local __info = {}
local __factory = {}
local __htabs = {}
local __stack = {}
local __captured = nil
local __serving = false
local __ABORT = setmetatable({}, {__tostring = function() return "MVABORT" end})
local __hset = {}
local __hval = {}
local function __mvchk(t, k, v)
    if __hset[v] then
        __htabs[t] = (__htabs[t] or 0) + 1
        __hval[v] = t
    end
    return v
end
"#;

const PART2: &str = r#"local function __is_handler(w)
    if __MONO then return true end
    local t = __hval[w]
    return t ~= nil and (__htabs[t] or 0) >= 2
end
"#;

const PART3: &str = r##"
for _, i in ipairs(__FACT) do
    local orig = __T[i]
    local fac = function(o, b, ...)
        if __captured and not __serving then error(__ABORT) end
        local f = orig(o, b, ...)
        local w
        if __HANDLER[i] then
            w = function(...)
                if __captured and not __serving then error(__ABORT) end
                if __is_handler(w) then
                    local __n, __nt = select("#", ...), 0
                    for __j = 1, __n do
                        if type(select(__j, ...)) == "table" then __nt = __nt + 1 end
                    end
                    if (not __NEWVM) or (__n >= 5 and __nt >= 2) then
                        local st = {}
                        for j = 1, #__stack do st[j] = __stack[j] end
                        __captured = {handler = w, args = table.pack(...), stack = st}
                        error(__ABORT)
                    end
                end
                local fr = {fn = w, args = table.pack(...)}
                __stack[#__stack + 1] = fr
                local r = table.pack(f(...))
                __stack[#__stack] = nil
                return table.unpack(r, 1, r.n)
            end
            __hset[w] = true
        else
            w = function(...)
                if __captured and not __serving then error(__ABORT) end
                local fr = {fn = w, args = table.pack(...)}
                __stack[#__stack + 1] = fr
                local r = table.pack(f(...))
                __stack[#__stack] = nil
                return table.unpack(r, 1, r.n)
            end
        end
        __info[w] = {elem = i, boxes = b, obj = o}
        return w
    end
    __factory[fac] = i
    __T[i] = fac
end
"##;

pub const DUMP_LUA: &str = r##"
local __ids = {}
local __nextid = 0
local __queue = {}
local __out = {}
local function __emit(s) __out[#__out + 1] = s end
local __builtin = {}
local __libtabs = {}
local __envs = {getfenv(), _G}
for _, env in ipairs(__envs) do
    for k, v in pairs(env) do
        if type(v) == "function" then __builtin[v] = k
        elseif type(v) == "table" and k ~= "_G" then
            __libtabs[v] = k
            for k2, v2 in pairs(v) do
                if type(v2) == "function" and __builtin[v2] == nil then __builtin[v2] = k .. "." .. k2 end
            end
        end
    end
    __libtabs[env] = "_G"
end
local function __ref(v)
    local t = type(v)
    if t == "table" or t == "function" or t == "userdata" or t == "thread" or t == "buffer" then
        local id = __ids[v]
        if not id then
            __nextid = __nextid + 1
            id = __nextid
            __ids[v] = id
            __queue[#__queue + 1] = v
        end
        return "R" .. id
    end
    return __ser(v)
end
local function __dumpall()
    local i = 1
    while i <= #__queue do
        local v = __queue[i]
        i = i + 1
        local id = __ids[v]
        local t = type(v)
        if t == "table" then
            if __libtabs[v] then
                __emit("O\t" .. id .. "\tT\tLIB\t" .. __libtabs[v])
            else
                local mt = getmetatable(v)
                __emit("O\t" .. id .. "\tT")
                if mt ~= nil then __emit("M\t" .. __ref(mt)) end
                for k, x in next, v do
                    __emit("K\t" .. __ref(k) .. "\t" .. __ref(x))
                end
            end
        elseif t == "function" then
            local info = __info[v]
            if info then
                __emit("O\t" .. id .. "\tF\tE\t" .. info.elem .. "\t" .. __ref(info.boxes) .. "\t" .. __ref(info.obj))
            elseif __factory[v] then
                __emit("O\t" .. id .. "\tF\tFAC\t" .. __factory[v])
            elseif __builtin[v] then
                __emit("O\t" .. id .. "\tF\tB\t" .. __builtin[v])
            else
                local src, line, nm, ar, va = debug.info(v, "slna")
                __emit("O\t" .. id .. "\tF\tU\t" .. tostring(src) .. ":" .. tostring(line) .. ":" .. tostring(nm) .. ":" .. tostring(ar) .. ":" .. tostring(va))
            end
        else
            __emit("O\t" .. id .. "\tX\t" .. t)
        end
    end
end
"##;

const PART4: &str = r##"
if not __captured then
    print("NOCAPTURE", tostring(__err))
    return
end
__emit("ROOT\tobj\t" .. __ref(__O))
__emit("ROOT\thandler\t" .. __ref(__captured.handler))
__emit("ROOT\targs\t" .. __ref(__captured.args))
local st = {}
for j, fr in ipairs(__captured.stack) do st[j] = {fr.fn, fr.args} end
__emit("ROOT\tstack\t" .. __ref(st))
local best, bestn = nil, 0
for t, n in pairs(__htabs) do if n > bestn then best, bestn = t, n end end
if best then __emit("ROOT\thtable\t" .. __ref(best)) end
__dumpall()
print(table.concat(__out, "\n"))
__out, __queue, __ids = nil, nil, nil
collectgarbage("collect")
__mvfill = string.rep("#", 16384)
__mvs, __mvsid, __mvn = {}, {}, 0
function __mvsput(i, s) __mvs[i] = s __mvsid[s] = i end
function __mvsreset() __mvs, __mvsid = {}, {} end
function __mvcall(name, ...)
    local f = __O[name]
    __serving = true
    local r = table.pack(pcall(f, ...))
    __serving = false
    if not r[1] then
        print("__R\tE" .. __hex(tostring(r[2])) .. "\t__END")
        print(__mvfill)
        return
    end
    local parts = {}
    for i = 2, r.n do
        local v = r[i]
        local t = type(v)
        if t == "string" and #v >= 2048 then
            local id = __mvsid[v]
            if id then
                parts[#parts + 1] = "K" .. id
            else
                __mvn = __mvn - 1
                __mvsput(__mvn, v)
                parts[#parts + 1] = "K" .. __mvn .. ":" .. __ser(v)
            end
        elseif t == "string" or t == "number" or t == "boolean" or t == "nil" then
            parts[#parts + 1] = __ser(v)
        else
            parts[#parts + 1] = "X"
        end
    end
    print("__R\t" .. table.concat(parts, "\t") .. "\t__END")
    print(__mvfill)
end
print("__MV_READY__")
print(__mvfill)
"##;

// Powered by LeakD

pub fn parse_value(tok: &str, objs: &Objs) -> Value {
    if let Some(rest) = tok.strip_prefix('R') {
        if let Ok(id) = rest.parse::<u64>() {
            return objs.get(&id).cloned().unwrap_or(Value::Nil);
        }
    }
    match deser(tok) {
        SerVal::Nil => Value::Nil,
        SerVal::Bool(b) => Value::Bool(b),
        SerVal::Int(i) => Value::Num(crate::common::py::Num::Int(Int128::from_i128(i))),
        SerVal::Float(f) => Value::Num(crate::common::py::Num::Float(f)),
        SerVal::Str(s) => Value::Str(Rc::from(s)),
        SerVal::Opaque(t) => Value::Opaque(t.into()),
    }
}

pub fn run_dump(sample: &Sample, coproc: bool, loop_elem: Option<i64>) -> Res<(Roots, Objs)> {
    let code = build_dump_harness(sample, loop_elem);
    let mut proc = None;
    let lines: Vec<String> = if coproc {
        let mut p = LuauCoproc::new(&code).map_err(|e| MvError::Runtime(e.to_string()))?;
        let lines = p
            .start_lines(600)
            .map_err(|e| MvError::Runtime(e.to_string()))?;
        proc = Some(p);
        lines
    } else {
        let out = run_luau(&code, 600).map_err(|e| MvError::Runtime(e.to_string()))?;
        let head = out.split("__MV_READY__").next().unwrap_or("");
        head.split('\n').map(|s| s.to_string()).collect()
    };
    if let Some(first) = lines.first() {
        if first.starts_with("NOCAPTURE") {
            return Err(MvError::Runtime(format!(
                "VM capture failed: {}",
                lines.join("\n").trim()
            )));
        }
    }
    let mut objs: Objs = HashMap::new();
    for ln in &lines {
        if !ln.starts_with("O\t") {
            continue;
        }
        let parts: Vec<&str> = ln.split('\t').collect();
        if parts.len() < 3 {
            continue;
        }
        let oid: u64 = parts[1].parse().unwrap_or(0);
        let v = match parts[2] {
            "T" => {
                let tag = if parts.len() > 3 && parts[3] == "LIB" && parts.len() > 4 {
                    Some(format!("LIB:{}", parts[4]))
                } else {
                    None
                };
                crate::vm::value::track_table(Value::Table(Rc::new(RefCell::new(HTable::new(
                    Some(oid),
                    tag,
                )))))
            }
            "F" => {
                let k = if parts.len() > 3 { parts[3] } else { "" };
                match k {
                    "E" => Value::Func(Rc::new(RefCell::new(HFunc {
                        id: oid as i64,
                        kind: "elem".into(),
                        elem: parts.get(4).and_then(|x| x.parse::<i64>().ok()),
                        boxes: None,
                        obj: None,
                        name: None,
                    }))),
                    "FAC" => Value::Func(Rc::new(RefCell::new(HFunc {
                        id: oid as i64,
                        kind: "factory".into(),
                        elem: parts.get(4).and_then(|x| x.parse::<i64>().ok()),
                        boxes: None,
                        obj: None,
                        name: None,
                    }))),
                    "B" => Value::Func(Rc::new(RefCell::new(HFunc {
                        id: oid as i64,
                        kind: "builtin".into(),
                        elem: None,
                        boxes: None,
                        obj: None,
                        name: parts.get(4).map(|s| s.to_string()),
                    }))),
                    _ => Value::Func(Rc::new(RefCell::new(HFunc {
                        id: oid as i64,
                        kind: "unknown".into(),
                        elem: None,
                        boxes: None,
                        obj: None,
                        name: parts.get(4).map(|s| s.to_string()),
                    }))),
                }
            }
            _ => Value::Func(Rc::new(RefCell::new(HFunc {
                id: oid as i64,
                kind: "opaque".into(),
                elem: None,
                boxes: None,
                obj: None,
                name: parts.get(3).map(|s| s.to_string()),
            }))),
        };
        objs.insert(oid, v);
    }
    let mut roots: HashMap<String, Value> = HashMap::new();
    let mut cur: Option<Value> = None;
    for ln in &lines {
        let parts: Vec<&str> = ln.split('\t').collect();
        if parts.is_empty() || parts[0].is_empty() {
            continue;
        }
        match parts[0] {
            "O" => {
                if parts.len() < 2 {
                    continue;
                }
                let oid: u64 = parts[1].parse().unwrap_or(0);
                cur = objs.get(&oid).cloned();
                if let Some(Value::Func(f)) = &cur {
                    let is_elem = f.borrow().kind == "elem";
                    if is_elem && parts.len() > 6 {
                        let boxes = parse_value(parts[5], &objs);
                        let obj = parse_value(parts[6], &objs);
                        let mut fb = f.borrow_mut();
                        fb.boxes = Some(boxes);
                        fb.obj = Some(obj);
                    }
                }
            }
            "K" => {
                if parts.len() < 3 {
                    continue;
                }
                let key = parse_value(parts[1], &objs);
                let val = parse_value(parts[2], &objs);
                if let Some(Value::Table(t)) = &cur {
                    t.borrow_mut().hash.set(PyKey::from_value(&key), val);
                }
            }
            "M" => {
                if parts.len() < 2 {
                    continue;
                }
                let meta = parse_value(parts[1], &objs);
                if let Some(Value::Table(t)) = &cur {
                    t.borrow_mut().meta = Some(std::rc::Rc::new(meta));
                }
            }
            "ROOT" => {
                if parts.len() < 3 {
                    continue;
                }
                roots.insert(parts[1].to_string(), parse_value(parts[2], &objs));
            }
            _ => {}
        }
    }
    let get = |name: &str| roots.get(name).cloned().unwrap_or(Value::Nil);
    let r = Roots {
        obj: get("obj"),
        handler: get("handler"),
        args: get("args"),
        stack: get("stack"),
        htable: roots.get("htable").cloned(),
        coproc: proc,
    };
    Ok((r, objs))
}

// LeakD deobfuscator - leakd.fr
