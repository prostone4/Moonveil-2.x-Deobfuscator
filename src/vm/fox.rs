// Made by LeakD

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::decompile::decomp_util::{expr_vars, stat_exprs, term_exprs};
use crate::ir::cfg::CFG;
use crate::ir::var::{var_id, FuncRef};
use crate::syntax::ast::*;
use crate::vm::engine::Engine;
use crate::vm::runtime::{deser, run_luau, SerVal, SERIALIZE_LUA};
use crate::vm::value::Value;

pub const MAX_PASSES: usize = 256;

pub type KeyRequests = Vec<(String, i64, Vec<i64>)>;
pub type FoxKeys = HashMap<(String, i64), HashMap<i64, Value>>;

pub fn roblox_model_source() -> &'static str {
    include_str!("../../assets/robloxmodel.luau")
}

pub fn one_line(src: &str) -> String {
    let mut lines = Vec::new();
    for ln in src.split('\n') {
        let t = ln.trim();
        if t.is_empty() || t.starts_with("--") {
            continue;
        }
        lines.push(t);
    }
    lines.join(" ")
}

fn long_string(s: &str) -> String {
    let mut n = 0;
    loop {
        let close = format!("]{}]", "=".repeat(n));
        if !s.contains(&close) {
            break;
        }
        n += 1;
    }
    let eq = "=".repeat(n);
    format!("[{}[{}]{}]", eq, s, eq)
}

const KEY_HARNESS: &str = r##"
local __M = __roblox_model(nil)
for _, n in ipairs(__PROBES) do __M.PROBES[n] = true end
local __game = __M.new_object("DataModel")
local __services = {}
for _, n in ipairs({"Workspace", "ReplicatedStorage", "Players", "Lighting", "StarterGui", "CoreGui",
        "RunService", "UserInputService", "TweenService", "HttpService", "TeleportService", "VirtualUser"}) do
    local s = __M.new_object(n)
    s.Parent = __game
    __services[n] = s
end
local __terrain = __M.new_object("Terrain")
__terrain.WorldToCell = function(_, p)
    return __M.Vector3.new(math.floor(p.X / 4), math.floor(p.Y / 4), math.floor(p.Z / 4))
end
__terrain.CellCornerToWorld = function(_, x, y, z)
    return __M.Vector3.new(x * 4, y * 4, z * 4)
end
__terrain.Parent = __services.Workspace
__services.Workspace.Terrain = __terrain
rawset(__game, "__services", __services)
local __env = setmetatable({
    Vector3 = __M.Vector3, CFrame = __M.CFrame, RaycastParams = __M.RaycastParams, Instance = __M.Instance,
    Ray = __M.Ray, UDim2 = __M.UDim2, Path2DControlPoint = __M.Path2DControlPoint,
    OverlapParams = __M.OverlapParams,
    game = __game, workspace = __services.Workspace, Workspace = __services.Workspace,
    debug = {traceback = __M.traceback, info = __M.info},
}, {__index = getfenv()})
local __Enum
local __EnumItem = {__call = function() error("attempt to call a EnumItem value", 2) end}
local __easingGroups = {}
local function __easingGroup(kind, names)
    local group = setmetatable({}, {__index = function(_, name)
        if not names[name] then error(tostring(name) .. " is not a valid member of " .. kind, 2) end
        return setmetatable({Name = name, __kind = kind}, __EnumItem)
    end})
    __easingGroups[group] = true
    return group
end
local __styles = __easingGroup("EasingStyle", {Sine = true, Quad = true, Cubic = true,
    Quart = true, Quint = true, Exponential = true})
local __directions = __easingGroup("EasingDirection", {In = true, Out = true, InOut = true})
__Enum = setmetatable({}, {
    __index = function(_, k)
        if k == "EasingStyle" then return __styles end
        if k == "EasingDirection" then return __directions end
        if type(k) == "string" and string.match(k, "^%u") and not __M.PROBES[k] then return setmetatable({}, __EnumItem) end
        error(tostring(k) .. " is not a valid member of \"Enums\"", 2)
    end,
    __call = function() error("attempt to call a userdata value", 2) end,
})
__services.TweenService.GetValue = function(_, alpha, style, direction)
    if type(alpha) ~= "number" or type(style) ~= "table" or style.__kind ~= "EasingStyle"
            or type(direction) ~= "table" or direction.__kind ~= "EasingDirection" then
        error("invalid TweenService:GetValue arguments", 2)
    end
    return __M.easingValue(alpha, style.Name, direction.Name)
end
local __rtype = type
__env.Enum = __Enum
__env.type = function(...)
    local v = ...
    if select("#", ...) > 0 and (rawequal(v, __Enum) or __M.is_modelled(v) or __easingGroups[v]
            or getmetatable(v) == __EnumItem) then
        return "userdata"
    end
    return __rtype(...)
end
__env.__MV_FOXKEY = function(id, ...)
    local parts = {}
    for i = 1, select("#", ...) do parts[i] = __ser((select(i, ...))) end
    print("__FOXKEY\t" .. id .. "\t" .. table.concat(parts, "\t"))
    coroutine.yield()
end
__env.task = {}
local __TASKWAIT = "\x01__FOX_TASKWAIT"
__env.task.wait = function(...)
    return (coroutine.yield(__TASKWAIT)) or 0
end
__env.task.spawn = function(f, ...)
    if type(f) ~= "function" then return f end
    local __t = coroutine.create(f)
    coroutine.resume(__t, ...)
end
__env.task.defer = __env.task.spawn
__env.task.delay = function(_t, f, ...)
    return __env.task.spawn(f, ...)
end
local __f = assert(loadstring(__SRC))
setfenv(__f, __env)
local __co = coroutine.create(__f)
local __ok, __err
local __waits = 0
while true do
    __ok, __err = coroutine.resume(__co)
    if not __ok then break end
    if coroutine.status(__co) ~= "suspended" then break end
    if __err ~= __TASKWAIT then break end
    __waits += 1
    if __waits >= 5000 then
        __ok, __err = false, "wait guard exhausted (a task.wait loop never reaches a key)"
        break
    end
end
print("__FOXEND\t" .. tostring(__ok) .. "\t" .. tostring(__err))
"##;

fn is_name_start(b: u8) -> bool {
    b == b'_' || (b as char).is_ascii_alphabetic()
}

fn is_name_char(b: u8) -> bool {
    b == b'_' || (b as char).is_ascii_alphanumeric()
}

pub fn probe_names(src: &str) -> HashSet<String> {
    let b = src.as_bytes();
    let mut out = HashSet::new();
    let mut i = 0;
    while i + 6 <= b.len() {
        if &b[i..i + 6] == b"find(\"" {
            let mut j = i + 6;
            if j < b.len() && is_name_start(b[j]) {
                let start = j;
                j += 1;
                while j < b.len() && is_name_char(b[j]) {
                    j += 1;
                }
                if j < b.len() && b[j] == b'"' && j + 1 < b.len() && b[j + 1] == b')' {
                    if let Ok(s) = std::str::from_utf8(&b[start..j]) {
                        out.insert(s.to_string());
                    }
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
    out
}

fn string_lit_value(tok: &str) -> String {
    let body = &tok[1..tok.len() - 1];
    let b = body.as_bytes();
    let mut out = String::new();
    let mut k = 0;
    while k < b.len() {
        let ch = b[k];
        if ch != b'\\' {
            out.push(ch as char);
            k += 1;
            continue;
        }
        k += 1;
        if k >= b.len() {
            break;
        }
        let c = b[k];
        match c {
            b'n' => {
                out.push('\n');
                k += 1;
            }
            b't' => {
                out.push('\t');
                k += 1;
            }
            b'r' => {
                out.push('\r');
                k += 1;
            }
            b'a' => {
                out.push('\u{7}');
                k += 1;
            }
            b'b' => {
                out.push('\u{8}');
                k += 1;
            }
            b'f' => {
                out.push('\u{c}');
                k += 1;
            }
            b'v' => {
                out.push('\u{b}');
                k += 1;
            }
            b'\\' => {
                out.push('\\');
                k += 1;
            }
            b'"' => {
                out.push('"');
                k += 1;
            }
            b'\'' => {
                out.push('\'');
                k += 1;
            }
            b'\n' => {
                out.push('\n');
                k += 1;
            }
            b'x' => {
                let hex = &body[k + 1..(k + 3).min(body.len())];
                if let Ok(v) = u32::from_str_radix(hex, 16) {
                    out.push(char::from_u32(v).unwrap_or('\0'));
                }
                k += 3;
            }
            c if c.is_ascii_digit() => {
                let mut j = k;
                while j < b.len() && j < k + 3 && b[j].is_ascii_digit() {
                    j += 1;
                }
                let v: u32 = body[k..j].parse().unwrap_or(0);
                out.push(char::from_u32(v).unwrap_or('\0'));
                k = j;
            }
            other => {
                out.push(other as char);
                k += 1;
            }
        }
    }
    out
}

fn split_args(src: &str, j: usize) -> (Option<Vec<String>>, usize) {
    let b = src.as_bytes();
    let mut args = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    let mut k = j;
    let n = b.len();
    while k < n {
        let ch = b[k];
        if ch == b'"' || ch == b'\'' {
            let q = ch;
            cur.push(ch as char);
            k += 1;
            while k < n {
                let c = b[k];
                cur.push(c as char);
                if c == b'\\' {
                    k += 1;
                    if k < n {
                        cur.push(b[k] as char);
                    }
                } else if c == q {
                    break;
                }
                k += 1;
            }
            k += 1;
            continue;
        }
        if ch == b'(' {
            depth += 1;
        } else if ch == b')' {
            if depth == 0 {
                args.push(cur.trim().to_string());
                return (Some(args), k + 1);
            }
            depth -= 1;
        } else if ch == b',' && depth == 0 {
            args.push(cur.trim().to_string());
            cur.clear();
            k += 1;
            continue;
        }
        cur.push(ch as char);
        k += 1;
    }
    (None, k)
}

fn literal_value(tok: &str) -> Option<Value> {
    if tok == "true" {
        return Some(Value::Bool(true));
    }
    if tok == "false" {
        return Some(Value::Bool(false));
    }
    if tok == "nil" {
        return Some(Value::Nil);
    }
    if tok.starts_with('"') || tok.starts_with('\'') {
        if tok.len() >= 2 && tok.ends_with(tok.as_bytes()[0] as char) {
            return Some(Value::Str(Rc::from(string_lit_value(tok))));
        }
        return None;
    }
    let (neg, body) = match tok.strip_prefix('-') {
        Some(b) => (true, b),
        None => (false, tok),
    };
    if !body.is_empty() && body.bytes().all(|c| c.is_ascii_digit()) {
        let v: i128 = body.parse().ok()?;
        return Some(Value::Num(Num::Int(if neg {
            Int128::from_i128(-v)
        } else {
            Int128::from_i128(v)
        })));
    }
    if !body.is_empty()
        && body
            .bytes()
            .next()
            .map(|c| c.is_ascii_digit() || c == b'.')
            .unwrap_or(false)
        && body.bytes().all(|c| {
            c.is_ascii_digit() || c == b'.' || c == b'e' || c == b'E' || c == b'+' || c == b'-'
        })
        && body.bytes().any(|c| c.is_ascii_digit())
    {
        let txt = if neg {
            format!("-{}", body)
        } else {
            body.to_string()
        };
        if let Ok(f) = txt.parse::<f64>() {
            return Some(Value::Num(Num::Float(f)));
        }
    }
    None
}

pub fn static_foxkeys(src: &str, requests: &KeyRequests) -> FoxKeys {
    let mut out: FoxKeys = HashMap::new();
    let mut i = 0usize;
    loop {
        let at = match src[i..].find("__MV_FOXKEY(") {
            Some(rel) => i + rel,
            None => break,
        };
        let rest = &src[at + 12..];
        let r = rest.trim_start();
        let digits: String = r.chars().take_while(|c| c.is_ascii_digit()).collect();
        if digits.is_empty() {
            i = at + 12;
            continue;
        }
        let rid: usize = match digits.parse() {
            Ok(v) => v,
            Err(_) => break,
        };
        let after_digits = at + 12 + (rest.len() - r.len()) + digits.len();
        let after_comma = match src[after_digits..].find(',') {
            Some(rel) => after_digits + rel + 1,
            None => {
                i = at + 12;
                continue;
            }
        };
        let (args, after) = split_args(src, after_comma);
        i = if args.is_some() { after } else { after_comma };
        let args = match args {
            Some(a) => a,
            None => continue,
        };
        if rid >= requests.len() {
            continue;
        }
        let (frame, pc, regs) = &requests[rid];
        let mut got: HashMap<i64, Value> = HashMap::new();
        for (pos, a) in args.iter().enumerate() {
            let v = match literal_value(a) {
                Some(v) => v,
                None => continue,
            };
            if pos < regs.len() {
                got.insert(regs[pos], v);
            }
        }
        if !got.is_empty() {
            out.insert((frame.clone(), *pc), got);
        }
    }
    out
}

// by prostone

fn ser_to_value(s: SerVal) -> Value {
    match s {
        SerVal::Nil => Value::Nil,
        SerVal::Bool(b) => Value::Bool(b),
        SerVal::Int(i) => Value::Num(Num::Int(Int128::from_i128(i))),
        SerVal::Float(f) => Value::Num(Num::Float(f)),
        SerVal::Str(s) => Value::Str(Rc::from(s)),
        SerVal::Opaque(t) => Value::Opaque(t.into()),
    }
}

pub fn evaluate_keys(src: &str, requests: &KeyRequests, timeout: u64) -> Res<FoxKeys> {
    let mut keys = static_foxkeys(src, requests);
    if !src.contains("__MV_FOXKEY(") {
        return Ok(keys);
    }
    let mut names: Vec<String> = probe_names(src).into_iter().collect();
    names.sort();
    let probes = names
        .iter()
        .map(|n| quote_string(n))
        .collect::<Vec<_>>()
        .join(", ");
    let code = format!(
        "{}{}\nlocal __SRC = {}\nlocal __PROBES = {{{}}}\n{}",
        SERIALIZE_LUA,
        roblox_model_source(),
        long_string(&one_line(src)),
        probes,
        KEY_HARNESS
    );
    let out = match run_luau(&code, timeout) {
        Ok(o) => o,
        Err(e) => {
            let msg = format!("key evaluation failed: {}", e);
            return Err(MvError::Fox(msg.chars().take(300).collect()));
        }
    };
    let mut dyn_keys: FoxKeys = HashMap::new();
    for ln in out.split('\n') {
        if !ln.starts_with("__FOXKEY\t") {
            continue;
        }
        let parts: Vec<&str> = ln.split('\t').collect();
        if parts.len() < 2 {
            continue;
        }
        let rid: i64 = match parts[1].trim().parse() {
            Ok(v) => v,
            Err(_) => continue,
        };
        if rid < 0 || rid as usize >= requests.len() {
            continue;
        }
        let (frame, pc, regs) = &requests[rid as usize];
        let vals: Vec<Value> = parts[2..].iter().map(|t| ser_to_value(deser(t))).collect();
        let mut got: HashMap<i64, Value> = HashMap::new();
        for (r, v) in regs.iter().zip(vals.iter()) {
            match v {
                Value::Opaque(_) => continue,
                other => {
                    got.insert(*r, other.clone());
                }
            }
        }
        if got.is_empty() {
            return Err(MvError::Fox(format!(
                "key of {} pc {} is not a plain value",
                frame, pc
            )));
        }
        dyn_keys.insert((frame.clone(), *pc), got);
    }
    keys.extend(dyn_keys);
    if keys.is_empty() {
        let end: Vec<&str> = out
            .split('\n')
            .filter(|l| l.starts_with("__FOXEND"))
            .collect();
        if let Some(e) = end.first() {
            if e.starts_with("__FOXEND\ttrue\tnil") {
                return Ok(HashMap::new());
            }
        }
        let detail = end.first().map(|s| s.to_string()).unwrap_or_else(|| {
            out.chars()
                .rev()
                .take(200)
                .collect::<String>()
                .chars()
                .rev()
                .collect()
        });
        return Err(MvError::Fox(format!(
            "no prototype key reached ({})",
            detail
        )));
    }
    Ok(keys)
}

fn subtree(root: &FuncRef) -> Vec<FuncRef> {
    let mut out = Vec::new();
    let mut stack = vec![root.clone()];
    while let Some(f) = stack.pop() {
        let children = f.borrow().children.clone();
        out.push(f);
        for c in children {
            stack.push(c);
        }
    }
    out
}

fn cfg_blocks(cfg: &CFG) -> Vec<crate::ir::cfg::Block> {
    cfg.blocks()
}

fn ir_names(f: &FuncRef) -> Vec<Node> {
    let fb = f.borrow();
    let cfg = fb.cfg.clone();
    let body = fb.body.clone();
    drop(fb);
    if cfg.is_none() {
        let mut out = Vec::new();
        if let Some(body) = body {
            for n in walk_block(&body) {
                if matches!(&*n.k(), Kind::Name { .. }) {
                    out.push(n);
                }
            }
        }
        return out;
    }
    let cfg = cfg.unwrap();
    let mut out: Vec<Node> = Vec::new();
    for b in cfg_blocks(&cfg) {
        let stats = b.borrow().stats.clone();
        for s in &stats {
            for e in stat_exprs(s) {
                expr_vars(&e, &mut out);
            }
            match &*s.k() {
                Kind::Assign { targets, .. } => {
                    for tg in targets.iter() {
                        if matches!(&*tg.k(), Kind::Name { .. }) {
                            out.push(tg.clone());
                        }
                    }
                }
                Kind::Close { var } => out.push(var.clone()),
                _ => {}
            }
        }
        for e in term_exprs(&b) {
            expr_vars(&e, &mut out);
        }
    }
    out
}

pub fn real_program(
    eng: &Engine,
    _funcs: &[FuncRef],
    bykey: &HashMap<Key, FuncRef>,
) -> Option<FuncRef> {
    let keyed_closures = &eng.keyed_closures;
    let first = *keyed_closures.first()?;
    let root = bykey.get(&Key::Id(first))?.clone();
    let inside: HashSet<u64> = subtree(&root)
        .iter()
        .map(|f| f.borrow().frame_id.unwrap_or(u64::MAX))
        .collect();
    for f in subtree(&root) {
        for n in ir_names(&f) {
            if let Kind::Name { var: Some(v), .. } = &*n.k() {
                let d = v.borrow();
                if d.is_ir && &*d.kind == "reg" {
                    let fid = d.frame.as_ref().map(|fr| fr.borrow().n).unwrap_or(u64::MAX);
                    if !inside.contains(&fid) {
                        return None;
                    }
                }
            }
        }
    }
    Some(root)
}

pub fn tail_program(body: &[Node]) -> Option<Node> {
    let last = body.last()?;
    let exprs = match &*last.k() {
        Kind::Return { exprs } if exprs.len() == 1 => exprs.clone(),
        _ => return None,
    };
    let c = &exprs[0];
    let (cf, cargs) = match &*c.k() {
        Kind::Call { func, args } => (func.clone(), args.clone()),
        _ => return None,
    };
    if !cargs.is_empty() {
        if !(cargs.len() == 1 && matches!(&*cargs[0].k(), Kind::Vararg)) {
            return None;
        }
    }
    let mut f = cf;
    loop {
        let next = match &*f.k() {
            Kind::Paren { expr } => expr.clone(),
            _ => break,
        };
        f = next;
    }
    let (params, is_vararg, fbody, pvars) = match &*f.k() {
        Kind::Function(fx) => (
            fx.params.clone(),
            fx.is_vararg,
            fx.body.clone(),
            fx.pvars.clone().unwrap_or_default(),
        ),
        _ => return None,
    };
    if !params.is_empty() || is_vararg {
        return None;
    }
    let mut inner: HashSet<u64> = pvars.iter().map(var_id).collect();
    for n in walk_block(&fbody) {
        match &*n.k() {
            Kind::Local(l) => {
                for v in l.vars.clone().unwrap_or_default() {
                    inner.insert(var_id(&v));
                }
            }
            Kind::LocalFunction(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    inner.insert(var_id(&v));
                }
            }
            Kind::NumFor(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    inner.insert(var_id(&v));
                }
            }
            Kind::GenFor(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    inner.insert(var_id(&v));
                }
            }
            Kind::Function(fx) => {
                for v in fx.pvars.clone().unwrap_or_default() {
                    inner.insert(var_id(&v));
                }
            }
            _ => {}
        }
    }
    for n in walk_block(&fbody) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if !inner.contains(&var_id(v)) {
                return None;
            }
        }
    }
    Some(f)
}

pub fn split_program(body: &[Node], root: &Node) -> (Vec<Node>, String) {
    let (rbody, pvars) = match &*root.k() {
        Kind::Function(f) => (f.body.clone(), f.pvars.clone().unwrap_or_default()),
        _ => return (Vec::new(), String::new()),
    };
    let mut prog: Vec<Node> = Vec::new();
    if !pvars.is_empty() {
        let names: Vec<String> = pvars.iter().map(crate::ir::var::var_name).collect();
        let local = Local(names, vec![Vararg()], None);
        if let Kind::Local(l) = &mut *local.km() {
            l.vars = Some(pvars.clone());
        }
        prog.push(local);
    }
    prog.extend(rbody);
    let saved = match &*root.k() {
        Kind::Function(f) => f.body.clone(),
        _ => Vec::new(),
    };
    if let Kind::Function(f) = &mut *root.km() {
        f.body = Vec::new();
    }
    let prologue = to_source(body, "\t", None);
    if let Kind::Function(f) = &mut *root.km() {
        f.body = saved;
    }
    (prog, prologue)
}

// Powered by LeakD
