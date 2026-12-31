// Powered by LeakD

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::syntax::ast::{walk, Call, Kind};
use crate::vm::engine::{
    builtin_expr, hget, lin_add, lin_count, multi_tail_get, py_key_value, raw_equal, table_len,
    Engine, IrItem, JournalEntry,
};
use crate::vm::luaeval::{is_num, lua_tonumber, num_to_str, truthy};
use crate::vm::value::*;

pub type BuiltinFn = fn(&mut Engine, Vec<Value>) -> Res<Vec<Value>>;

fn builtin_with_id(id: i64, name: &str) -> Value {
    Value::Func(Rc::new(RefCell::new(HFunc {
        id,
        kind: "builtin".into(),
        elem: None,
        boxes: None,
        obj: None,
        name: Some(name.to_string()),
    })))
}

fn builtin(name: &str) -> Value {
    builtin_with_id(-10, name)
}

fn key(s: &str) -> PyKey {
    PyKey::Str(Rc::from(s))
}

fn arg(args: &[Value], i: usize) -> Value {
    args.get(i).cloned().unwrap_or(Value::Nil)
}

fn arg_opt(args: &[Value], i: usize) -> Option<Value> {
    args.get(i).cloned().filter(|v| !v.is_nil())
}

fn is_sym_value(v: &Value) -> bool {
    matches!(v, Value::Sym(_) | Value::SymMulti(_) | Value::Lin(_))
}

fn any_sym(args: &[Value]) -> bool {
    args.iter().any(is_sym_value)
}

fn is_zero_num(v: &Value) -> bool {
    match v {
        Value::Num(Num::Int(i)) => *i == 0,
        Value::Num(Num::Float(f)) => *f == 0.0,
        _ => false,
    }
}

fn py_truthy(v: &Value) -> bool {
    match v {
        Value::Nil => false,
        Value::Bool(b) => *b,
        Value::Num(Num::Int(i)) => *i != 0,
        Value::Num(Num::Float(f)) => *f != 0.0,
        Value::Str(s) => !s.is_empty(),
        _ => true,
    }
}

fn norm_key(v: &Value) -> Value {
    match v {
        Value::Num(Num::Float(f)) if f.is_finite() && f.fract() == 0.0 && f.abs() < 1.7e38 => {
            Value::Num(Num::Int(Int128::from_i128(*f as i128)))
        }
        other => other.clone(),
    }
}

fn as_int(v: &Value) -> Res<i128> {
    match v {
        Value::Num(Num::Int(i)) => Ok((*i).to_i128()),
        Value::Num(Num::Float(f)) => {
            if f.is_nan() || f.is_infinite() {
                Err(MvError::Lua(Value::string(
                    "number has no integer representation",
                )))
            } else {
                Ok(f.floor() as i128)
            }
        }
        Value::Bool(b) => Ok(if *b { 1 } else { 0 }),
        Value::Str(s) => match lua_tonumber(s) {
            Some(n) => as_int(&Value::Num(n)),
            None => Err(MvError::Unsupported(format!(
                "expected integer, got {}",
                display(v)
            ))),
        },
        _ => Err(MvError::Unsupported(format!(
            "expected integer, got {}",
            display(v)
        ))),
    }
}

fn as_u32(v: &Value) -> Res<u32> {
    let i = as_int(v)?;
    Ok(i.rem_euclid(1i128 << 32) as u32)
}

fn str_of(v: &Value) -> Res<String> {
    match v {
        Value::Str(s) => Ok(s.to_string()),
        Value::Num(n) => Ok(num_to_str(n)),
        _ => Err(MvError::Unsupported(format!(
            "expected string, got {}",
            display(v)
        ))),
    }
}

fn py_str_value(v: &Value) -> String {
    match v {
        Value::Nil => "None".to_string(),
        Value::Bool(b) => if *b { "True" } else { "False" }.to_string(),
        Value::Num(n) => n.py_repr(),
        Value::Str(s) => s.to_string(),
        other => display(other),
    }
}

fn num_or_bool(v: &Value) -> Option<f64> {
    match v {
        Value::Num(n) => Some(n.as_f64()),
        Value::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
        _ => None,
    }
}

fn py_gt(a: &Value, b: &Value) -> Option<bool> {
    if let (Some(x), Some(y)) = (num_or_bool(a), num_or_bool(b)) {
        return Some(x > y);
    }
    if let (Value::Str(x), Value::Str(y)) = (a, b) {
        return Some(x > y);
    }
    None
}

fn py_lt(a: &Value, b: &Value) -> Option<bool> {
    if let (Some(x), Some(y)) = (num_or_bool(a), num_or_bool(b)) {
        return Some(x < y);
    }
    if let (Value::Str(x), Value::Str(y)) = (a, b) {
        return Some(x < y);
    }
    None
}

fn as_float(v: &Value) -> Res<f64> {
    match v {
        Value::Num(Num::Int(i)) => Ok((*i).to_i128() as f64),
        Value::Num(Num::Float(f)) => Ok(*f),
        Value::Bool(b) => Ok(if *b { 1.0 } else { 0.0 }),
        Value::Str(s) => {
            let t = s.trim();
            let tl = t.to_lowercase();
            match tl.as_str() {
                "inf" | "+inf" | "infinity" | "+infinity" => Ok(f64::INFINITY),
                "-inf" | "-infinity" => Ok(f64::NEG_INFINITY),
                "nan" | "+nan" | "-nan" => Ok(f64::NAN),
                _ => tl.parse::<f64>().map_err(|_| {
                    MvError::Unsupported(format!("expected number, got {}", display(v)))
                }),
            }
        }
        _ => Err(MvError::Unsupported(format!(
            "expected number, got {}",
            display(v)
        ))),
    }
}

fn sym_call(eng: &mut Engine, name: &str, args: Vec<Value>) -> Res<Vec<Value>> {
    eng.symbolic_call(builtin_expr(name), args)
}

fn pure_sym_call(eng: &mut Engine, name: &str, args: &[Value]) -> Res<Vec<Value>> {
    let air = eng.args_ir(args)?;
    let v = eng.mat(Call(builtin_expr(name), air))?;
    Ok(vec![v])
}

fn table_get(t: &Rc<RefCell<HTable>>, k: i128) -> Value {
    hget(t, &Value::Num(Num::Int(Int128::from_i128(k)))).unwrap_or(Value::Nil)
}

fn b_select(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let n = arg(&args, 0);
    let rest: &[Value] = if args.len() > 1 { &args[1..] } else { &[] };
    let tail = match rest.last() {
        Some(Value::SymMulti(m)) => Some(m.clone()),
        _ => None,
    };
    let fixed: &[Value] = if tail.is_some() {
        &rest[..rest.len() - 1]
    } else {
        rest
    };
    if matches!(&n, Value::Str(s) if &**s == "#") {
        if let Some(m) = &tail {
            let count = lin_add(
                &lin_count(m),
                &Value::Num(Num::Int(Int128::from_i128(fixed.len() as i128))),
                1,
            );
            return Ok(vec![count]);
        }
        return Ok(vec![Value::int(fixed.len() as i128)]);
    }
    if is_sym_value(&n) {
        return Err(MvError::Unsupported("select with symbolic index".into()));
    }
    let n = as_int(&n)?;
    if n < 0 {
        if tail.is_some() {
            return Err(MvError::Unsupported(
                "negative select on symbolic list".into(),
            ));
        }
        let start = (fixed.len() as i128).saturating_add(n).max(0) as usize;
        return Ok(fixed[start..].to_vec());
    }
    if n < 1 {
        return Err(MvError::Lua(Value::string("bad argument to select")));
    }
    if n - 1 < fixed.len() as i128 {
        let mut out = fixed[(n - 1) as usize..].to_vec();
        if let Some(m) = tail {
            out.push(Value::SymMulti(m));
        }
        return Ok(out);
    }
    if let Some(m) = tail {
        let off = m.offset + (n - 1 - fixed.len() as i128) as i64;
        return Ok(vec![Value::SymMulti(Rc::new(SymMulti {
            var: m.var.clone(),
            offset: off,
        }))]);
    }
    Ok(Vec::new())
}

fn b_type(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let v = arg(&args, 0);
    if is_sym_value(&v) && eng.type_guesses.is_some() {
        let i = eng.type_calls;
        eng.type_calls += 1;
        let g = eng.type_guesses.as_ref().unwrap();
        let t = if i < g.len() {
            g[i].clone()
        } else {
            "number".to_string()
        };
        return Ok(vec![Value::string(&t)]);
    }
    if is_sym_value(&v) {
        let r = pure_sym_call(eng, "type", &[v])?;
        if eng.type_syms.is_some() {
            if let Some(Value::Sym(_)) = r.first() {
                let val = r[0].clone();
                let id = crate::vm::engine::oid(&val);
                eng.type_syms.as_mut().unwrap().insert(id, val);
            }
        }
        return Ok(r);
    }
    match crate::vm::engine::lua_type(&v) {
        Some(t) => Ok(vec![Value::string(t)]),
        None => Err(MvError::Unsupported(format!("type of {}", display(&v)))),
    }
}

fn b_setmetatable(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    if let Value::Table(tab) = &t {
        let usable = tab.borrow().escaped.is_none();
        if usable {
            let mt = arg(&args, 1);
            tab.borrow_mut().meta = if mt.is_nil() {
                None
            } else {
                Some(std::rc::Rc::new(mt))
            };
            return Ok(vec![t.clone()]);
        }
    }
    sym_call(eng, "setmetatable", args)
}

fn b_getmetatable(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    if let Value::Table(tab) = &t {
        let (meta, guard) = {
            let b = tab.borrow();
            let meta = b.meta.clone();
            let guard = match meta.as_deref() {
                Some(Value::Table(mt)) => hget(mt, &Value::string("__metatable")),
                _ => None,
            };
            (meta, guard)
        };
        if let Some(p) = guard {
            return Ok(vec![p]);
        }
        return Ok(vec![meta.map(|m| (*m).clone()).unwrap_or(Value::Nil)]);
    }
    if let Value::Str(_) = &t {
        return Ok(vec![eng.string_meta.clone()]);
    }
    if is_sym_value(&t) {
        return pure_sym_call(eng, "getmetatable", &args);
    }
    Ok(vec![Value::Nil])
}

fn b_rawget(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let k = arg(&args, 1);
    if matches!(&t, Value::Table(_)) && !is_sym_value(&k) {
        return Ok(vec![eng.rawget(&t, &k)?]);
    }
    pure_sym_call(eng, "rawget", &args)
}

fn b_rawset(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let k = arg(&args, 1);
    let v = arg(&args, 2);
    if let Value::Table(tab) = &t {
        if !is_sym_value(&k) {
            let nk = PyKey::from_value(&norm_key(&k));
            let born = tab.borrow().born;
            let old = match tab.borrow().hash.get(&nk) {
                Some(x) if !x.is_nil() => Some(x.clone()),
                _ => None,
            };
            if eng.journal.is_some() && born != eng.gen {
                if let Some(j) = eng.journal.as_mut() {
                    j.push((tab.clone(), nk.clone(), old));
                }
            }
            if v.is_nil() {
                if tab.borrow().hash.contains(&nk) {
                    tab.borrow_mut().hash.set(nk, Value::Nil);
                }
            } else {
                tab.borrow_mut().hash.set(nk, v);
            }
            return Ok(vec![t.clone()]);
        }
    }
    sym_call(eng, "rawset", args)
}

fn b_rawequal(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let a = arg(&args, 0);
    let b = arg(&args, 1);
    if is_sym_value(&a) || is_sym_value(&b) {
        return pure_sym_call(eng, "rawequal", &args);
    }
    Ok(vec![Value::Bool(raw_equal(&a, &b))])
}

fn b_rawlen(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    if let Value::Table(tab) = &t {
        return Ok(vec![Value::int(table_len(&tab.borrow()) as i128)]);
    }
    if let Value::Str(s) = &t {
        return Ok(vec![Value::int(s.chars().count() as i128)]);
    }
    pure_sym_call(eng, "rawlen", &args)
}

fn b_next(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let k = arg(&args, 1);
    let tab = match &t {
        Value::Table(x) => x.clone(),
        _ => return sym_call(eng, "next", args),
    };
    let items: Vec<(PyKey, Value)> = tab.borrow().hash.items();
    let mut idx = if k.is_nil() {
        0
    } else {
        let nk = PyKey::from_value(&norm_key(&k));
        match items.iter().position(|(x, _)| *x == nk) {
            Some(p) => p + 1,
            None => return Err(MvError::Lua(Value::string("invalid key to next"))),
        }
    };
    while idx < items.len() && items[idx].1.is_nil() {
        idx += 1;
    }
    if idx >= items.len() {
        return Ok(vec![Value::Nil]);
    }
    Ok(vec![py_key_value(&items[idx].0), items[idx].1.clone()])
}

// LeakD deobfuscator - leakd.fr

thread_local! {
    static NEXT_FN: RefCell<Option<Value>> = RefCell::new(None);
    static IPAIRS_FN: RefCell<Option<Value>> = RefCell::new(None);
}

fn next_value() -> Value {
    NEXT_FN.with(|c| {
        let mut b = c.borrow_mut();
        if b.is_none() {
            *b = Some(builtin_with_id(-1, "next"));
        }
        b.as_ref().unwrap().clone()
    })
}

fn ipairs_iter_value() -> Value {
    IPAIRS_FN.with(|c| {
        let mut b = c.borrow_mut();
        if b.is_none() {
            *b = Some(builtin_with_id(-2, "__ipairs_iter"));
        }
        b.as_ref().unwrap().clone()
    })
}

fn b_pairs(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    if matches!(&t, Value::Table(_)) {
        return Ok(vec![next_value(), t, Value::Nil]);
    }
    sym_call(eng, "pairs", args)
}

fn b_ipairs_iter(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let i = arg(&args, 1);
    let i = match &i {
        Value::Num(Num::Int(n)) => Value::Num(Num::Int(*n + Int128::ONE)),
        Value::Num(Num::Float(f)) => Value::Num(Num::Float(f + 1.0)),
        _ => {
            return Err(MvError::Unsupported(
                "ipairs iterator on symbolic control".into(),
            ))
        }
    };
    let v = eng.index(&t, &i)?;
    if v.is_nil() {
        return Ok(vec![Value::Nil]);
    }
    Ok(vec![i, v])
}

fn b_ipairs(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    if matches!(&t, Value::Table(_)) {
        return Ok(vec![ipairs_iter_value(), t, Value::int(0)]);
    }
    sym_call(eng, "ipairs", args)
}

fn b_tostring(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let v = arg(&args, 0);
    if is_sym_value(&v) {
        return pure_sym_call(eng, "tostring", &[v]);
    }
    let s = match &v {
        Value::Nil => "nil".to_string(),
        Value::Bool(true) => "true".to_string(),
        Value::Bool(false) => "false".to_string(),
        Value::Num(n) => num_to_str(n),
        Value::Str(s) => s.to_string(),
        _ => return Err(MvError::Unsupported(format!("tostring of {}", display(&v)))),
    };
    Ok(vec![Value::string(&s)])
}

fn b_tonumber(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let v = arg(&args, 0);
    let base = arg(&args, 1);
    if is_sym_value(&v) || is_sym_value(&base) {
        return pure_sym_call(eng, "tonumber", &args);
    }
    if !base.is_nil() {
        let b = as_int(&base)?;
        let s = py_str_value(&v);
        let s = s.trim().to_lowercase();
        return Ok(vec![match parse_int_base(&s, b) {
            Some(n) => Value::Num(Num::Int(Int128::from_i128(n))),
            None => Value::Nil,
        }]);
    }
    if is_num(&v) {
        return Ok(vec![v]);
    }
    if let Value::Str(s) = &v {
        return Ok(vec![match lua_tonumber(s) {
            Some(n) => Value::Num(n),
            None => Value::Nil,
        }]);
    }
    Ok(vec![Value::Nil])
}

fn parse_int_base(s: &str, base0: i128) -> Option<i128> {
    let s = s.trim();
    let (neg, body) = if let Some(r) = s.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = s.strip_prefix('+') {
        (false, r)
    } else {
        (false, s)
    };
    let mut base = base0;
    let mut body = body;
    if base == 0 {
        let low = body.to_lowercase();
        if low.starts_with("0x") {
            base = 16;
            body = &body[2..];
        } else if low.starts_with("0o") {
            base = 8;
            body = &body[2..];
        } else if low.starts_with("0b") {
            base = 2;
            body = &body[2..];
        } else {
            base = 10;
        }
    }
    if !(2..=36).contains(&base) {
        return None;
    }
    if body.is_empty() {
        return None;
    }
    let nchars = body.chars().count();
    let mut val: i128 = 0;
    let mut any = false;
    for (idx, c) in body.chars().enumerate() {
        if c == '_' {
            if idx == 0 || idx + 1 == nchars {
                return None;
            }
            continue;
        }
        let d = c.to_digit(36)? as i128;
        if d >= base {
            return None;
        }
        val = val.checked_mul(base)?.checked_add(d)?;
        any = true;
    }
    if !any {
        return None;
    }
    Some(if neg { -val } else { val })
}

fn b_error(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    Err(MvError::ErrorCall(arg(&args, 0)))
}

fn b_assert(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let v = arg(&args, 0);
    if is_sym_value(&v) {
        return sym_call(eng, "assert", args);
    }
    if !truthy(&v) {
        let msg = arg_opt(&args, 1).unwrap_or_else(|| Value::string("assertion failed!"));
        return Err(MvError::Lua(msg));
    }
    Ok(args)
}

fn ir_may_fault(ir: &[IrItem]) -> bool {
    for item in ir {
        let node = match item {
            IrItem::Stat(n) => Some(n),
            IrItem::Branch(n, _) => Some(n),
            IrItem::Snap(_) => None,
        };
        if let Some(n) = node {
            if walk(n)
                .iter()
                .any(|x| matches!(&*x.k(), Kind::Call { .. } | Kind::Method { .. }))
            {
                return true;
            }
        }
    }
    false
}

fn discard_effects(eng: &mut Engine, n0: usize, jn0: Option<usize>) {
    eng.ir.truncate(n0);
    if let Some(jn0) = jn0 {
        if let Some(j) = eng.journal.as_mut() {
            let sub: Vec<JournalEntry> = j.split_off(jn0);
            for (t, k, old) in sub.into_iter().rev() {
                match old {
                    Some(v) => {
                        t.borrow_mut().hash.set(k, v);
                    }
                    None => {
                        t.borrow_mut().hash.remove(&k);
                    }
                }
            }
        }
    }
}

fn b_pcall(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let f = arg(&args, 0);
    if is_sym_value(&f) {
        return sym_call(eng, "pcall", args);
    }
    let n0 = eng.ir.len();
    let jn0 = eng.journal.as_ref().map(|j| j.len());
    let rest: Vec<Value> = if args.len() > 1 {
        args[1..].to_vec()
    } else {
        Vec::new()
    };
    let r = match eng.call(f, rest) {
        Ok(r) => r,
        Err(MvError::Lua(v)) => return Ok(vec![Value::Bool(false), v]),
        Err(MvError::ErrorCall(v)) => return Ok(vec![Value::Bool(false), v]),
        Err(e) => return Err(e),
    };
    if ir_may_fault(&eng.ir[n0..]) {
        discard_effects(eng, n0, jn0);
        return sym_call(eng, "pcall", args);
    }
    let mut out = vec![Value::Bool(true)];
    out.extend(r);
    Ok(out)
}

fn unpack_multi_tail(tab: &HTable, i: i128) -> Res<Vec<Value>> {
    let (idx, m) = match tab.multi_tail.as_ref() {
        Some(x) => (x.0, &x.1),
        None => return Ok(Vec::new()),
    };
    let idx_i = idx as i128;
    if idx_i.saturating_sub(i) > 1_000_000 {
        return Err(MvError::Unsupported("unpack range too large".into()));
    }
    let mut out = Vec::new();
    let mut k = i;
    while k < idx_i {
        out.push(match tab.hash.get(&PyKey::Int(k)) {
            Some(v) if !v.is_nil() => v.clone(),
            _ => Value::Nil,
        });
        k += 1;
    }
    let off = m.offset + std::cmp::max(0, i - idx_i) as i64;
    out.push(Value::SymMulti(Rc::new(SymMulti {
        var: m.var.clone(),
        offset: off,
    })));
    Ok(out)
}

pub fn b_unpack(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let i = arg_opt(&args, 1).unwrap_or_else(|| Value::int(1));
    let j = arg(&args, 2);
    if let Value::RegFile(rf) = &t {
        if j.is_nil() {
            return Err(MvError::Unsupported("unpack(regs) without bound".into()));
        }
        let iv = range_bound(&i);
        let jv = range_bound(&j);
        return eng.regs_range(rf, &iv, &jv);
    }
    if let Value::Table(tab) = &t {
        if j.is_nil() {
            let has_tail = tab.borrow().multi_tail.is_some();
            if has_tail {
                let i_int = as_int(&i)?;
                let b = tab.borrow();
                return unpack_multi_tail(&b, i_int);
            }
            if is_sym_value(&i) {
                return Err(MvError::Unsupported("symbolic unpack bounds".into()));
            }
            let i_int = as_int(&i)?;
            let n = table_len(&tab.borrow()) as i128;
            return Ok(unpack_numeric(tab, i_int, n));
        }
        if let Value::Lin(l) = &j {
            let i_int = as_int(&i)?;
            let tail = tab.borrow().multi_tail.clone();
            let (idx, m) = match tail {
                Some(x) => (x.0, x.1.clone()),
                None => {
                    return Err(MvError::Unsupported(
                        "symbolic unpack bound on concrete table".into(),
                    ))
                }
            };
            let inner = lin_add(
                &lin_count(&m),
                &Value::Num(Num::Int(Int128::from_i128(idx as i128 - 1))),
                1,
            );
            let d = lin_add(l, &inner, -1);
            if !is_zero_num(&d) {
                return Err(MvError::Unsupported("unpack bound mismatch".into()));
            }
            let mut out = Vec::new();
            let mut k = i_int;
            while k < idx as i128 {
                out.push(table_get(tab, k));
                k += 1;
            }
            let off = m.offset + std::cmp::max(0, i_int - idx as i128) as i64;
            out.push(Value::SymMulti(Rc::new(SymMulti {
                var: m.var.clone(),
                offset: off,
            })));
            return Ok(out);
        }
        if is_sym_value(&j) || is_sym_value(&i) {
            return Err(MvError::Unsupported("symbolic unpack bounds".into()));
        }
        let i_int = as_int(&i)?;
        let j_int = as_int(&j)?;
        if j_int.saturating_sub(i_int) > 100000 {
            return Err(MvError::Unsupported(format!(
                "unpack range too large ({}..{})",
                i_int, j_int
            )));
        }
        return Ok(unpack_numeric(tab, i_int, j_int));
    }
    if is_sym_value(&t) {
        return sym_call(eng, "unpack", args);
    }
    Err(MvError::Unsupported(format!("unpack of {}", display(&t))))
}

fn range_bound(v: &Value) -> Value {
    match v {
        Value::Num(Num::Float(f)) => Value::Num(Num::Int(Int128::from_i128(*f as i128))),
        other => other.clone(),
    }
}

fn unpack_numeric(tab: &Rc<RefCell<HTable>>, i: i128, j: i128) -> Vec<Value> {
    let mut out = Vec::new();
    let mut k = i;
    while k <= j {
        let has_tail = tab.borrow().multi_tail.is_some();
        if has_tail {
            if let Some(mt) = tab.borrow().multi_tail.clone() {
                if k >= mt.0 as i128 {
                    let v =
                        multi_tail_get(&tab.borrow(), &Value::Num(Num::Int(Int128::from_i128(k))))
                            .unwrap_or(Value::Nil);
                    out.push(v);
                    k += 1;
                    continue;
                }
            }
        }
        out.push(table_get(tab, k));
        k += 1;
    }
    out
}

fn b_table_pack(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let mut t = HTable::new(None, None);
    t.fresh = true;
    t.born = eng.gen;
    let mut n: i64 = 0;
    for (i, v) in args.iter().enumerate() {
        let idx = i as i64 + 1;
        if let Value::SymMulti(m) = v {
            t.multi_tail = Some(std::rc::Rc::new((idx, m.clone())));
            let count = lin_add(
                &lin_count(m),
                &Value::Num(Num::Int(Int128::from_i128(idx as i128 - 1))),
                1,
            );
            t.hash.set(key("n"), count);
            return Ok(vec![Value::table(t)]);
        }
        if !v.is_nil() {
            t.hash.set(PyKey::Int(idx as i128), v.clone());
        }
        n = idx;
    }
    t.hash
        .set(key("n"), Value::Num(Num::Int(Int128::from_i128(n as i128))));
    Ok(vec![Value::table(t)])
}

// LeakD | leakd.fr

fn b_table_create(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let n = arg(&args, 0);
    let v = arg(&args, 1);
    let mut t = HTable::new(None, Some("create".to_string()));
    t.fresh = true;
    t.born = eng.gen;
    if !v.is_nil() && is_num(&n) {
        let ni = as_int(&n)?;
        if ni > 1_000_000 {
            return Err(MvError::Unsupported("table.create too large".into()));
        }
        let mut k: i128 = 1;
        while k <= ni {
            t.hash.set(PyKey::Int(k), v.clone());
            k += 1;
        }
    }
    Ok(vec![Value::table(t)])
}

fn b_table_move(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let a1 = arg(&args, 0);
    let f_v = arg(&args, 1);
    let e_v = arg(&args, 2);
    let t_v = arg(&args, 3);
    let a2 = arg_opt(&args, 4).unwrap_or_else(|| a1.clone());
    if is_sym_value(&f_v) || is_sym_value(&t_v) {
        return Err(MvError::Unsupported(
            "table.move with symbolic positions".into(),
        ));
    }
    let f = as_int(&f_v)?;
    let tpos = as_int(&t_v)? as i64;
    if let Value::Lin(l) = &e_v {
        let vals: Vec<Value> = if let Value::RegFile(rf) = &a1 {
            eng.regs_range(rf, &Value::Num(Num::Int(Int128::from_i128(f))), &e_v)?
        } else if let Value::Table(tab) = &a1 {
            let tail = tab.borrow().multi_tail.clone();
            let (idx, m) = match tail {
                Some(x) => (x.0, x.1.clone()),
                None => {
                    return Err(MvError::Unsupported(
                        "table.move with symbolic count".into(),
                    ))
                }
            };
            let inner = lin_add(
                &lin_count(&m),
                &Value::Num(Num::Int(Int128::from_i128(idx as i128 - 1))),
                1,
            );
            let d = lin_add(l, &inner, -1);
            if !is_zero_num(&d) {
                return Err(MvError::Unsupported("table.move bound mismatch".into()));
            }
            let mut out = Vec::new();
            let mut k = f;
            while k < idx as i128 {
                out.push(table_get(tab, k));
                k += 1;
            }
            let off = m.offset + std::cmp::max(0, f - idx as i128) as i64;
            out.push(Value::SymMulti(Rc::new(SymMulti {
                var: m.var.clone(),
                offset: off,
            })));
            out
        } else {
            return Err(MvError::Unsupported(
                "table.move with symbolic count".into(),
            ));
        };
        eng.store_values(&a2, tpos, vals, false)?;
        return Ok(vec![a2]);
    }
    if is_sym_value(&e_v) {
        return Err(MvError::Unsupported("table.move with symbolic end".into()));
    }
    let e = as_int(&e_v)?;
    if e < f {
        return Ok(vec![a2]);
    }
    let mut vals = Vec::new();
    let mut k = f;
    while k <= e {
        vals.push(eng.index(&a1, &Value::Num(Num::Int(Int128::from_i128(k))))?);
        if vals.len() > 1_000_000 {
            return Err(MvError::Unsupported("table.move range too large".into()));
        }
        k += 1;
    }
    eng.store_values(&a2, tpos, vals, true)?;
    Ok(vec![a2])
}

fn b_table_insert(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let tab = match &t {
        Value::Table(x) => x.clone(),
        _ => return sym_call(eng, "table.insert", args),
    };
    if tab.borrow().escaped.is_some() {
        return sym_call(eng, "table.insert", args);
    }
    if args.len() == 2 {
        let n = table_len(&tab.borrow());
        eng.setindex(
            &t,
            &Value::Num(Num::Int(Int128::from_i128(n as i128 + 1))),
            &args[1],
        )?;
        return Ok(Vec::new());
    }
    if args.len() < 2 {
        return Err(MvError::Unsupported("table.insert argument".into()));
    }
    let pos = as_int(&args[1])?;
    let n = table_len(&tab.borrow()) as i128;
    if n - pos > 1_000_000 {
        return Err(MvError::Unsupported("table.insert range too large".into()));
    }
    let mut k = n;
    while k >= pos {
        let cur = table_get(&tab, k);
        eng.setindex(&t, &Value::Num(Num::Int(Int128::from_i128(k + 1))), &cur)?;
        k -= 1;
    }
    if args.len() < 3 {
        return Err(MvError::Unsupported("table.insert argument".into()));
    }
    eng.setindex(&t, &Value::Num(Num::Int(Int128::from_i128(pos))), &args[2])?;
    Ok(Vec::new())
}

fn b_table_remove(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let tab = match &t {
        Value::Table(x) => x.clone(),
        _ => return sym_call(eng, "table.remove", args),
    };
    if tab.borrow().escaped.is_some() {
        return sym_call(eng, "table.remove", args);
    }
    let n = table_len(&tab.borrow()) as i128;
    let pos = match arg_opt(&args, 1) {
        Some(v) => as_int(&v)?,
        None => n,
    };
    if n == 0 {
        return Ok(vec![Value::Nil]);
    }
    let v = table_get(&tab, pos);
    if n - pos > 1_000_000 {
        return Err(MvError::Unsupported("table.remove range too large".into()));
    }
    let mut k = pos;
    while k < n {
        let nxt = table_get(&tab, k + 1);
        eng.setindex(&t, &Value::Num(Num::Int(Int128::from_i128(k))), &nxt)?;
        k += 1;
    }
    eng.setindex(&t, &Value::Num(Num::Int(Int128::from_i128(n))), &Value::Nil)?;
    Ok(vec![v])
}

fn b_table_concat(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    let tab = match &t {
        Value::Table(x) => x.clone(),
        _ => return sym_call(eng, "table.concat", args),
    };
    let sep = match arg_opt(&args, 1) {
        Some(Value::Str(s)) => s.to_string(),
        Some(v) if py_truthy(&v) => {
            return Err(MvError::Unsupported("table.concat separator".into()))
        }
        _ => String::new(),
    };
    let i_v = {
        let a = arg_opt(&args, 2).unwrap_or_else(|| Value::int(1));
        if py_truthy(&a) {
            a
        } else {
            Value::int(1)
        }
    };
    let i = as_int(&i_v)?;
    let j = match arg_opt(&args, 3) {
        Some(v) => as_int(&v)?,
        None => table_len(&tab.borrow()) as i128,
    };
    let mut parts: Vec<String> = Vec::new();
    let mut k = i;
    while k <= j {
        match hget(&tab, &Value::Num(Num::Int(Int128::from_i128(k)))) {
            Some(Value::Str(s)) => parts.push(s.to_string()),
            Some(Value::Num(n)) => parts.push(num_to_str(&n)),
            _ => return Err(MvError::Unsupported("table.concat on non-string".into())),
        }
        k += 1;
    }
    Ok(vec![Value::string(&parts.join(&sep))])
}

fn b_table_clear(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let t = arg(&args, 0);
    if let Value::Table(tab) = &t {
        let keys: Vec<Value> = tab
            .borrow()
            .hash
            .keys()
            .into_iter()
            .map(|k| py_key_value(&k))
            .collect();
        for k in keys {
            eng.setindex(&t, &k, &Value::Nil)?;
        }
        return Ok(Vec::new());
    }
    sym_call(eng, "table.clear", args)
}

fn sidx(i: i128, n: i128) -> i128 {
    if i < 0 {
        n.saturating_add(i).saturating_add(1).max(1)
    } else if i == 0 {
        1
    } else {
        i
    }
}

fn str_byte_vals(s: &str, i0: i128, j0: Option<i128>) -> Vec<i128> {
    let chars: Vec<char> = s.chars().collect();
    let n = chars.len() as i128;
    let mut i = i0;
    let mut j = j0.unwrap_or(i0);
    if i < 0 {
        i = n.saturating_add(i).saturating_add(1);
    }
    if j < 0 {
        j = n.saturating_add(j).saturating_add(1);
    }
    i = i.max(1);
    j = j.min(n);
    let mut out = Vec::new();
    let mut k = i;
    while k <= j {
        out.push(chars[(k - 1) as usize] as u32 as i128);
        k += 1;
    }
    out
}

fn str_sub_str(s: &str, i0: i128, j0: Option<i128>) -> String {
    let chars: Vec<char> = s.chars().collect();
    let n = chars.len() as i128;
    let mut i = i0;
    let mut j = j0.unwrap_or(-1);
    if i < 0 {
        i = n.saturating_add(i).saturating_add(1).max(1);
    } else if i == 0 {
        i = 1;
    }
    if j < 0 {
        j = n.saturating_add(j).saturating_add(1);
    } else if j > n {
        j = n;
    }
    if i > j || j <= 0 || i > n {
        return String::new();
    }
    let start = (i - 1).max(0) as usize;
    let end = j.min(n) as usize;
    if start >= end {
        return String::new();
    }
    chars[start..end].iter().collect()
}

fn str_find_from(s: &str, p: &str, start_zero: i128) -> Option<i128> {
    let sc: Vec<char> = s.chars().collect();
    let pc: Vec<char> = p.chars().collect();
    let n = sc.len() as i128;
    let plen = pc.len() as i128;
    if start_zero > n {
        return None;
    }
    let mut i = start_zero.max(0);
    while i + plen <= n {
        let mut ok = true;
        for t in 0..plen as usize {
            if sc[i as usize + t] != pc[t] {
                ok = false;
                break;
            }
        }
        if ok {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn s_byte(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return sym_call(eng, "string.byte", args);
    }
    let i_v = arg_opt(&args, 1).unwrap_or_else(|| Value::int(1));
    let i = as_int(&i_v)?;
    let j = match arg_opt(&args, 2) {
        Some(v) => Some(as_int(&v)?),
        None => None,
    };
    let arg0 = arg(&args, 0);
    let bytes: Option<Rc<Vec<u8>>> = match &arg0 {
        Value::Str(s) => latin1_bytes_byte_cached(s).ok(),
        Value::Num(n) => {
            let small: Rc<str> = Rc::from(num_to_str(n).as_str());
            latin1_bytes_byte_cached(&small).ok()
        }
        _ => None,
    };
    if let Some(bytes) = bytes {
        let n = bytes.len() as i128;
        let mut lo = i;
        let mut hi = j.unwrap_or(i);
        if lo < 0 {
            lo = n.saturating_add(lo).saturating_add(1);
        }
        if hi < 0 {
            hi = n.saturating_add(hi).saturating_add(1);
        }
        lo = lo.max(1);
        hi = hi.min(n);
        let mut out: Vec<Value> = Vec::new();
        let mut k = lo;
        while k <= hi {
            out.push(Value::int(bytes[(k - 1) as usize] as i128));
            k += 1;
        }
        return Ok(out);
    }
    let s = str_of(&arg0)?;
    Ok(str_byte_vals(&s, i, j)
        .into_iter()
        .map(Value::int)
        .collect())
}

fn s_char(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.char", &args);
    }
    let mut out = String::new();
    for a in &args {
        let v = as_int(a)? & 0xFF;
        out.push(char::from_u32(v as u32).unwrap_or('\u{0}'));
    }
    Ok(vec![Value::string(&out)])
}

fn s_sub(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.sub", &args);
    }
    let s = str_of(&arg(&args, 0))?;
    let i_v = arg_opt(&args, 1).unwrap_or_else(|| Value::int(1));
    let i = as_int(&i_v)?;
    let j = match arg_opt(&args, 2) {
        Some(v) => Some(as_int(&v)?),
        None => None,
    };
    Ok(vec![Value::string(&str_sub_str(&s, i, j))])
}

fn s_rep(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.rep", &args);
    }
    let s = str_of(&arg(&args, 0))?;
    let n = as_int(&arg(&args, 1))?;
    let sep = match arg_opt(&args, 2) {
        Some(Value::Str(sep)) if !sep.is_empty() => Some(sep.to_string()),
        Some(v) if py_truthy(&v) => {
            return Err(MvError::Unsupported("string.rep separator".into()))
        }
        _ => None,
    };
    if n <= 0 {
        return Ok(vec![Value::string("")]);
    }
    let unit = s.chars().count() + sep.as_ref().map(|x| x.chars().count()).unwrap_or(0);
    if (unit as i128).saturating_mul(n) > 64_000_000 {
        return Err(MvError::Unsupported("string.rep result too large".into()));
    }
    let mut out = String::new();
    for k in 0..n {
        if k > 0 {
            if let Some(sep) = &sep {
                out.push_str(sep);
            }
        }
        out.push_str(&s);
    }
    Ok(vec![Value::string(&out)])
}

// LeakD - made by prostone

fn s_len(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.len", &args);
    }
    Ok(vec![Value::int(
        str_of(&arg(&args, 0))?.chars().count() as i128
    )])
}

fn s_lower(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.lower", &args);
    }
    Ok(vec![Value::string(&str_of(&arg(&args, 0))?.to_lowercase())])
}

fn s_upper(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.upper", &args);
    }
    Ok(vec![Value::string(&str_of(&arg(&args, 0))?.to_uppercase())])
}

fn s_reverse(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.reverse", &args);
    }
    let s: String = str_of(&arg(&args, 0))?.chars().rev().collect();
    Ok(vec![Value::string(&s)])
}

fn is_type_call(v: &Value) -> bool {
    let sym = match v {
        Value::Sym(s) => s,
        _ => return false,
    };
    let mut e = sym.e.clone();
    let replaced = {
        let k = e.k();
        if let Kind::Name { var: Some(var), .. } = &*k {
            if crate::ir::var::is_ir(var) {
                var.borrow().expr.clone()
            } else {
                None
            }
        } else {
            None
        }
    };
    if let Some(x) = replaced {
        e = x;
    }
    if let Kind::Call { func, .. } = &*e.k() {
        if let Kind::Name { name, .. } = &*func.k() {
            return &**name == "type" || &**name == "typeof";
        }
    }
    false
}

const GMATCH_SLOTS: usize = 16;

struct GmatchState {
    chars: Vec<char>,
    i: usize,
    last: u64,
}

thread_local! {
    static GMATCH: RefCell<Vec<Option<GmatchState>>> = RefCell::new(Vec::new());
    static GMATCH_CLOCK: Cell<u64> = Cell::new(0);
}

fn gmatch_new(s: &str) -> usize {
    GMATCH.with(|g| {
        let mut slots = g.borrow_mut();
        while slots.len() < GMATCH_SLOTS {
            slots.push(None);
        }
        let clock = GMATCH_CLOCK.with(|c| {
            let n = c.get() + 1;
            c.set(n);
            n
        });
        let mut chosen: Option<usize> = None;
        for (i, slot) in slots.iter().enumerate() {
            match slot {
                None => {
                    chosen = Some(i);
                    break;
                }
                Some(st) if st.i >= st.chars.len() => {
                    chosen = Some(i);
                    break;
                }
                _ => {}
            }
        }
        let idx = match chosen {
            Some(i) => i,
            None => {
                let mut best = 0usize;
                let mut bestv = u64::MAX;
                for (i, slot) in slots.iter().enumerate() {
                    if let Some(st) = slot {
                        if st.last < bestv {
                            bestv = st.last;
                            best = i;
                        }
                    }
                }
                best
            }
        };
        slots[idx] = Some(GmatchState {
            chars: s.chars().collect(),
            i: 0,
            last: clock,
        });
        idx
    })
}

fn gmatch_step(slot: usize) -> Vec<Value> {
    GMATCH.with(|g| {
        let mut slots = g.borrow_mut();
        let st = match slots.get_mut(slot).and_then(|x| x.as_mut()) {
            Some(s) => s,
            None => return vec![Value::Nil],
        };
        if st.i >= st.chars.len() {
            return vec![Value::Nil];
        }
        let c = st.chars[st.i];
        st.i += 1;
        st.last = GMATCH_CLOCK.with(|clock| {
            let n = clock.get() + 1;
            clock.set(n);
            n
        });
        vec![Value::string(&c.to_string())]
    })
}

macro_rules! gmatch_slot_fns {
    ($( $name:ident => $idx:expr ),* $(,)?) => {
        $(
            fn $name(_eng: &mut Engine, _args: Vec<Value>) -> Res<Vec<Value>> {
                Ok(gmatch_step($idx))
            }
        )*
        const GMATCH_FNS: &[BuiltinFn] = &[$( $name as BuiltinFn ),*];
    };
}

gmatch_slot_fns!(
    gmatch_slot_0 => 0,
    gmatch_slot_1 => 1,
    gmatch_slot_2 => 2,
    gmatch_slot_3 => 3,
    gmatch_slot_4 => 4,
    gmatch_slot_5 => 5,
    gmatch_slot_6 => 6,
    gmatch_slot_7 => 7,
    gmatch_slot_8 => 8,
    gmatch_slot_9 => 9,
    gmatch_slot_10 => 10,
    gmatch_slot_11 => 11,
    gmatch_slot_12 => 12,
    gmatch_slot_13 => 13,
    gmatch_slot_14 => 14,
    gmatch_slot_15 => 15,
);

fn gmatch_slot_name(i: usize) -> String {
    format!("__gmatch_iter_{}", i)
}

fn gmatch_value(slot: usize) -> Value {
    Value::Func(Rc::new(RefCell::new(HFunc {
        id: -3,
        kind: "builtin".into(),
        elem: None,
        boxes: Some(Value::Opaque(format!("iter:{}", slot).into())),
        obj: None,
        name: Some(gmatch_slot_name(slot)),
    })))
}

fn b_gmatch_iter_direct(_eng: &mut Engine, _args: Vec<Value>) -> Res<Vec<Value>> {
    Err(MvError::Unsupported("gmatch iter direct".into()))
}

fn s_gmatch(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let mut args = args;
    let a0 = arg(&args, 0);
    if is_type_call(&a0) && !any_sym(&args[1..]) {
        let mut a2 = vec![Value::string("function")];
        a2.extend_from_slice(&args[1..]);
        args = a2;
    }
    if any_sym(&args) {
        return Err(MvError::Unsupported("gmatch on symbolic string".into()));
    }
    let s = str_of(&arg(&args, 0))?;
    let pat = str_of(&arg(&args, 1))?;
    if pat != "." {
        return Err(MvError::Unsupported(format!("gmatch pattern '{}'", pat)));
    }
    let slot = gmatch_new(&s);
    Ok(vec![gmatch_value(slot)])
}

fn s_find(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return sym_call(eng, "string.find", args);
    }
    let s = str_of(&arg(&args, 0))?;
    let p = str_of(&arg(&args, 1))?;
    let init_v = arg_opt(&args, 2).unwrap_or_else(|| Value::int(1));
    let init = as_int(&init_v)?;
    let plain = arg(&args, 3);
    let n = s.chars().count() as i128;
    let init = sidx(init, n);
    let magic = "^$*+?.([%-";
    if py_truthy(&plain) || !p.chars().any(|c| magic.contains(c)) {
        return Ok(match str_find_from(&s, &p, init - 1) {
            Some(k) => vec![Value::int(k + 1), Value::int(k + p.chars().count() as i128)],
            None => vec![Value::Nil],
        });
    }
    Err(MvError::Unsupported("string.find with pattern".into()))
}

fn s_gsub(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    let subject = arg(&args, 0);
    let pattern = arg(&args, 1);
    let repl = arg(&args, 2);
    if is_sym_value(&subject)
        || is_sym_value(&pattern)
        || is_sym_value(&repl)
        || args.len() > 3
        || str_of(&pattern)? != "."
    {
        return sym_call(eng, "string.gsub", args);
    }
    let subject = str_of(&subject)?;
    let literal = match &repl {
        Value::Str(r) if r.contains('%') => return sym_call(eng, "string.gsub", args),
        Value::Str(r) => Some(r.to_string()),
        Value::Num(n) => Some(num_to_str(n)),
        _ => None,
    };
    let n0 = eng.ir.len();
    let jn0 = eng.journal.as_ref().map(|j| j.len());
    let mut out = String::with_capacity(subject.len());
    let mut count = 0i128;
    for c in subject.chars() {
        count += 1;
        if let Some(r) = &literal {
            out.push_str(r);
            continue;
        }
        let whole = Value::string(&c.to_string());
        let got = match &repl {
            Value::Table(t) => hget(t, &whole).unwrap_or(Value::Nil),
            f => eng
                .call(f.clone(), vec![whole])?
                .into_iter()
                .next()
                .unwrap_or(Value::Nil),
        };
        if eng.ir.len() != n0 || is_sym_value(&got) {
            discard_effects(eng, n0, jn0);
            return sym_call(eng, "string.gsub", args);
        }
        match got {
            Value::Nil | Value::Bool(false) => out.push(c),
            v => out.push_str(&str_of(&v)?),
        }
    }
    Ok(vec![Value::string(&out), Value::int(count)])
}

fn py_int_of(v: &Value) -> Option<i128> {
    match v {
        Value::Num(Num::Int(i)) => Some((*i).to_i128()),
        Value::Num(Num::Float(f)) => {
            if f.is_finite() {
                Some(*f as i128)
            } else {
                None
            }
        }
        Value::Bool(b) => Some(if *b { 1 } else { 0 }),
        _ => None,
    }
}

fn py_int_exact(v: &Value) -> Option<i128> {
    match v {
        Value::Num(Num::Int(i)) => Some((*i).to_i128()),
        Value::Bool(b) => Some(if *b { 1 } else { 0 }),
        _ => None,
    }
}

fn int_digits(n: i128, base: u32, upper: bool) -> String {
    if n == 0 {
        return "0".to_string();
    }
    let mut v = n.unsigned_abs();
    let mut buf: Vec<u8> = Vec::new();
    while v > 0 {
        let d = (v % base as u128) as u32;
        buf.push(std::char::from_digit(d, base).unwrap() as u8);
        v /= base as u128;
    }
    buf.reverse();
    let s = String::from_utf8(buf).unwrap_or_default();
    if upper {
        s.to_uppercase()
    } else {
        s
    }
}

fn exp_suffix(exp: i32) -> String {
    let sign = if exp < 0 { '-' } else { '+' };
    let a = exp.abs();
    if a < 10 {
        format!("e{}0{}", sign, a)
    } else {
        format!("e{}{}", sign, a)
    }
}

fn fmt_fixed(a: f64, prec: usize, alt: bool) -> String {
    let mut s = format!("{:.*}", prec, a);
    if alt && prec == 0 {
        s.push('.');
    }
    s
}

fn fmt_exp(a: f64, prec: usize, alt: bool) -> String {
    let s = format!("{:.*e}", prec, a);
    let (mant, ex) = s.split_once('e').unwrap_or((s.as_str(), "0"));
    let e: i32 = ex.parse().unwrap_or(0);
    let mut m = mant.to_string();
    if alt && prec == 0 {
        m.push('.');
    }
    format!("{}{}", m, exp_suffix(e))
}

fn strip_frac_zeros(s: &str) -> String {
    if !s.contains('.') {
        return s.to_string();
    }
    let mut t = s.trim_end_matches('0').to_string();
    if t.ends_with('.') {
        t.pop();
    }
    t
}

fn fmt_general(a: f64, prec: usize, alt: bool) -> String {
    let p = if prec == 0 { 1 } else { prec };
    let sci = format!("{:.*e}", p - 1, a);
    let (mant, ex) = sci.split_once('e').unwrap_or((sci.as_str(), "0"));
    let e: i32 = ex.parse().unwrap_or(0);
    if e < -4 || e >= p as i32 {
        let mut m = mant.to_string();
        if alt {
            if p == 1 {
                m.push('.');
            }
        } else {
            m = strip_frac_zeros(&m);
        }
        format!("{}{}", m, exp_suffix(e))
    } else {
        let fprec = (p as i32 - 1 - e).max(0) as usize;
        let mut s = format!("{:.*}", fprec, a);
        if alt {
            if fprec == 0 {
                s.push('.');
            }
            s
        } else {
            strip_frac_zeros(&s)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn assemble(
    neg: bool,
    plus: bool,
    space: bool,
    prefix: &str,
    body: &str,
    width: Option<i64>,
    minus: bool,
    zero: bool,
    allow_zero: bool,
) -> String {
    let sign = if neg {
        "-"
    } else if plus {
        "+"
    } else if space {
        " "
    } else {
        ""
    };
    let core_len = sign.chars().count() + prefix.chars().count() + body.chars().count();
    let w = width.unwrap_or(0).max(0) as usize;
    let mut s = String::new();
    if w <= core_len {
        s.push_str(sign);
        s.push_str(prefix);
        s.push_str(body);
        return s;
    }
    let pad = w - core_len;
    if minus {
        s.push_str(sign);
        s.push_str(prefix);
        s.push_str(body);
        for _ in 0..pad {
            s.push(' ');
        }
    } else if zero && allow_zero {
        s.push_str(sign);
        s.push_str(prefix);
        for _ in 0..pad {
            s.push('0');
        }
        s.push_str(body);
    } else {
        for _ in 0..pad {
            s.push(' ');
        }
        s.push_str(sign);
        s.push_str(prefix);
        s.push_str(body);
    }
    s
}

// leakd.fr

fn percent_format(fmt: &str, args: &[Value]) -> Option<String> {
    let chars: Vec<char> = fmt.chars().collect();
    let mut out = String::new();
    let mut i = 0usize;
    let mut ai = 0usize;
    while i < chars.len() {
        let c = chars[i];
        i += 1;
        if c != '%' {
            out.push(c);
            continue;
        }
        if i < chars.len() && chars[i] == '%' {
            out.push('%');
            i += 1;
            continue;
        }
        let mut minus = false;
        let mut plus = false;
        let mut space = false;
        let mut zero = false;
        let mut alt = false;
        while i < chars.len() {
            match chars[i] {
                '-' => {
                    minus = true;
                    i += 1;
                }
                '+' => {
                    plus = true;
                    i += 1;
                }
                ' ' => {
                    space = true;
                    i += 1;
                }
                '0' => {
                    zero = true;
                    i += 1;
                }
                '#' => {
                    alt = true;
                    i += 1;
                }
                _ => break,
            }
        }
        let mut width: Option<i64> = None;
        if i < chars.len() && chars[i] == '*' {
            i += 1;
            let v = args.get(ai)?;
            ai += 1;
            let w = py_int_exact(v)? as i64;
            if w < 0 {
                minus = true;
                width = Some(-w);
            } else {
                width = Some(w);
            }
        } else {
            let mut w: i64 = 0;
            let mut any = false;
            while i < chars.len() && chars[i].is_ascii_digit() {
                any = true;
                w = w
                    .saturating_mul(10)
                    .saturating_add(chars[i].to_digit(10)? as i64);
                i += 1;
            }
            if any {
                width = Some(w);
            }
        }
        let mut prec: Option<usize> = None;
        if i < chars.len() && chars[i] == '.' {
            i += 1;
            if i < chars.len() && chars[i] == '*' {
                i += 1;
                let v = args.get(ai)?;
                ai += 1;
                let p = py_int_exact(v)? as i64;
                if p >= 0 {
                    prec = Some(p as usize);
                }
            } else {
                let mut p: i64 = 0;
                while i < chars.len() && chars[i].is_ascii_digit() {
                    p = p
                        .saturating_mul(10)
                        .saturating_add(chars[i].to_digit(10)? as i64);
                    i += 1;
                }
                prec = Some(p as usize);
            }
        }
        if width.map(|w| w > 1_000_000).unwrap_or(false) {
            return None;
        }
        if prec.map(|p| p > 1_000_000).unwrap_or(false) {
            return None;
        }
        if i >= chars.len() {
            return None;
        }
        let conv = chars[i];
        i += 1;
        let v = args.get(ai)?.clone();
        ai += 1;
        match conv {
            's' => {
                let mut body = py_str_value(&v);
                if let Some(p) = prec {
                    body = body.chars().take(p).collect();
                }
                out.push_str(&assemble(
                    false, false, false, "", &body, width, minus, false, false,
                ));
            }
            'd' | 'i' | 'u' => {
                let n = py_int_of(&v)?;
                format_int_into(
                    &mut out, n, 10, false, prec, alt, width, minus, plus, space, zero,
                );
            }
            'o' | 'x' | 'X' => {
                let n = py_int_exact(&v)?;
                let base = if conv == 'o' { 8 } else { 16 };
                format_int_into(
                    &mut out,
                    n,
                    base,
                    conv == 'X',
                    prec,
                    alt,
                    width,
                    minus,
                    plus,
                    space,
                    zero,
                );
            }
            'c' => {
                let body = match &v {
                    Value::Num(Num::Int(n)) => {
                        if *n < 0 || *n > 0x10FFFF {
                            return None;
                        }
                        char::from_u32((*n).to_i128() as u32)?.to_string()
                    }
                    Value::Bool(b) => char::from_u32(if *b { 1 } else { 0 })?.to_string(),
                    Value::Str(s) => {
                        let mut it = s.chars();
                        match (it.next(), it.next()) {
                            (Some(c), None) => c.to_string(),
                            _ => return None,
                        }
                    }
                    _ => return None,
                };
                out.push_str(&assemble(
                    false, false, false, "", &body, width, minus, false, false,
                ));
            }
            'e' | 'E' | 'f' | 'F' | 'g' | 'G' => {
                let f = match &v {
                    Value::Num(Num::Int(n)) => (*n).to_i128() as f64,
                    Value::Num(Num::Float(f)) => *f,
                    Value::Bool(b) => {
                        if *b {
                            1.0
                        } else {
                            0.0
                        }
                    }
                    _ => return None,
                };
                let neg = f.is_sign_negative() && !f.is_nan();
                let a = if f.is_nan() { f } else { f.abs() };
                let p = prec.unwrap_or(6);
                let mut body = if a.is_nan() {
                    "nan".to_string()
                } else if a.is_infinite() {
                    "inf".to_string()
                } else {
                    match conv {
                        'f' | 'F' => fmt_fixed(a, p, alt),
                        'e' | 'E' => fmt_exp(a, p, alt),
                        _ => fmt_general(a, p, alt),
                    }
                };
                if matches!(conv, 'E' | 'F' | 'G') {
                    body = body.to_uppercase();
                }
                out.push_str(&assemble(
                    neg, plus, space, "", &body, width, minus, true, true,
                ));
            }
            _ => return None,
        }
    }
    if ai != args.len() {
        return None;
    }
    Some(out)
}

#[allow(clippy::too_many_arguments)]
fn format_int_into(
    out: &mut String,
    n: i128,
    base: u32,
    upper: bool,
    prec: Option<usize>,
    alt: bool,
    width: Option<i64>,
    minus: bool,
    plus: bool,
    space: bool,
    zero: bool,
) {
    let mut digits = int_digits(n, base, upper);
    if let Some(p) = prec {
        while digits.chars().count() < p {
            digits.insert(0, '0');
        }
    }
    let prefix = if alt && base == 8 {
        "0o"
    } else if alt && base == 16 {
        if upper {
            "0X"
        } else {
            "0x"
        }
    } else {
        ""
    };
    let allow_zero = true;
    out.push_str(&assemble(
        n < 0,
        plus,
        space,
        prefix,
        &digits,
        width,
        minus,
        zero,
        allow_zero,
    ));
}

fn s_format(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.format", &args);
    }
    let fmt = str_of(&arg(&args, 0))?;
    let vals: Vec<Value> = if args.len() > 1 {
        args[1..].to_vec()
    } else {
        Vec::new()
    };
    match percent_format(&fmt, &vals) {
        Some(s) => Ok(vec![Value::string(&s)]),
        None => Err(MvError::Unsupported("string.format".into())),
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Endian {
    Little,
    Big,
}

fn latin1_bytes(s: &str) -> Res<Vec<u8>> {
    crate::common::py::string_to_latin1(s)
        .ok_or_else(|| MvError::Unsupported("string is not latin-1 encodable".into()))
}

fn decode_latin1(b: &[u8]) -> String {
    let mut out = Vec::with_capacity(b.len() + b.len() / 2);
    for &x in b {
        if x < 0x80 {
            out.push(x);
        } else {
            out.push(0xC0 | (x >> 6));
            out.push(0x80 | (x & 0x3F));
        }
    }
    unsafe { String::from_utf8_unchecked(out) }
}

thread_local! {
    static LATIN1_CACHE: std::cell::RefCell<Option<(usize, Rc<str>, Rc<Vec<u8>>)>> =
        std::cell::RefCell::new(None);
}

pub fn clear_latin1_caches() {
    LATIN1_CACHE.with(|c| *c.borrow_mut() = None);
    LATIN1_CHAR_CACHE.with(|c| *c.borrow_mut() = None);
}

fn latin1_bytes_cached(s: &Rc<str>) -> Res<Rc<Vec<u8>>> {
    let key = Rc::as_ptr(s) as *const u8 as usize;
    let hit = LATIN1_CACHE.with(|c| {
        let c = c.borrow();
        match c.as_ref() {
            Some((k, os, bytes)) if *k == key && Rc::ptr_eq(os, s) => Some(bytes.clone()),
            _ => None,
        }
    });
    if let Some(bytes) = hit {
        return Ok(bytes);
    }
    let v = crate::common::py::string_to_latin1(s)
        .ok_or_else(|| MvError::Unsupported("string is not latin-1 encodable".into()))?;
    let rc = Rc::new(v);
    LATIN1_CACHE.with(|c| {
        *c.borrow_mut() = Some((key, s.clone(), rc.clone()));
    });
    Ok(rc)
}

thread_local! {
    static LATIN1_CHAR_CACHE: std::cell::RefCell<Option<(usize, Rc<str>, Rc<Vec<u8>>)>> =
        std::cell::RefCell::new(None);
}

fn latin1_bytes_byte_cached(s: &Rc<str>) -> Res<Rc<Vec<u8>>> {
    let key = Rc::as_ptr(s) as *const u8 as usize;
    let hit = LATIN1_CHAR_CACHE.with(|c| {
        let c = c.borrow();
        match c.as_ref() {
            Some((k, os, bytes)) if *k == key && Rc::ptr_eq(os, s) => Some(bytes.clone()),
            _ => None,
        }
    });
    if let Some(bytes) = hit {
        return Ok(bytes);
    }
    let v = crate::common::py::string_to_latin1(s)
        .ok_or_else(|| MvError::Unsupported("string is not latin-1 encodable".into()))?;
    let rc = Rc::new(v);
    LATIN1_CHAR_CACHE.with(|c| {
        *c.borrow_mut() = Some((key, s.clone(), rc.clone()));
    });
    Ok(rc)
}

fn read_bytes<'a>(data: &'a [u8], off: i128, size: i128) -> Res<&'a [u8]> {
    let end = off + size;
    if off < 0 || size < 0 || end > data.len() as i128 {
        return Err(MvError::EnvKeyed(format!(
            "string.unpack out of range ({} at {})",
            size, off
        )));
    }
    Ok(&data[off as usize..end as usize])
}

fn bytes_uint(b: &[u8], endian: Endian) -> u128 {
    let mut v: u128 = 0;
    match endian {
        Endian::Little => {
            for &x in b.iter().rev() {
                v = (v << 8) | x as u128;
            }
        }
        Endian::Big => {
            for &x in b {
                v = (v << 8) | x as u128;
            }
        }
    }
    v
}

fn bytes_int(b: &[u8], endian: Endian) -> i128 {
    let u = bytes_uint(b, endian);
    let bits = b.len() * 8;
    if bits == 0 {
        return 0;
    }
    if bits >= 128 {
        return u as i128;
    }
    if (u >> (bits - 1)) & 1 == 1 {
        (u as i128) - (1i128 << bits)
    } else {
        u as i128
    }
}

fn read_uint(data: &[u8], off: i128, size: usize, endian: Endian) -> Res<u128> {
    if size > 16 {
        return Err(MvError::Unsupported("string.unpack integer size".into()));
    }
    Ok(bytes_uint(read_bytes(data, off, size as i128)?, endian))
}

fn read_int(data: &[u8], off: i128, size: usize, endian: Endian, signed: bool) -> Res<i128> {
    if size > 16 {
        return Err(MvError::Unsupported("string.unpack integer size".into()));
    }
    let b = read_bytes(data, off, size as i128)?;
    Ok(if signed {
        bytes_int(b, endian)
    } else {
        bytes_uint(b, endian) as i128
    })
}

// leakd.fr - by prostone

fn float_or_int(f: f64) -> Value {
    if f.fract() == 0.0 && f.abs() < 9007199254740992.0 {
        if f == 0.0 && f.is_sign_negative() {
            Value::Float(f)
        } else {
            Value::Num(Num::Int(Int128::from_i128(f as i128)))
        }
    } else {
        Value::Float(f)
    }
}

fn s_unpack(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return sym_call(eng, "string.unpack", args);
    }
    let fmt = str_of(&arg(&args, 0))?;
    let datav = arg(&args, 1);
    let data_rc: Rc<str> = match &datav {
        Value::Str(s) => s.clone(),
        Value::Num(n) => Rc::from(num_to_str(n).as_str()),
        other => {
            return Err(MvError::Unsupported(format!(
                "expected string, got {}",
                display(other)
            )))
        }
    };
    let data_owned = latin1_bytes_cached(&data_rc)?;
    let data: &[u8] = data_owned.as_slice();
    let pos = match arg_opt(&args, 2) {
        Some(v) => as_int(&v)?,
        None => 1,
    };
    let mut off: i128 = pos - 1;
    let mut endian = Endian::Little;
    let mut out: Vec<Value> = Vec::new();
    let fc: Vec<char> = fmt.chars().collect();
    let mut i = 0usize;
    while i < fc.len() {
        let c = fc[i];
        i += 1;
        if c == '<' || c == '=' {
            endian = Endian::Little;
            continue;
        }
        if c == '>' {
            endian = Endian::Big;
            continue;
        }
        if c == '!' || c == ' ' {
            continue;
        }
        let mut n = String::new();
        while i < fc.len() && fc[i].is_ascii_digit() {
            n.push(fc[i]);
            i += 1;
        }
        let nsize: Option<usize> = if n.is_empty() {
            None
        } else {
            n.parse::<usize>().ok()
        };
        match c {
            'b' | 'B' => {
                let v = read_int(&data, off, 1, endian, c == 'b')?;
                out.push(Value::Num(Num::Int(Int128::from_i128(v))));
                off += 1;
            }
            'h' | 'H' => {
                let v = read_int(&data, off, 2, endian, c == 'h')?;
                out.push(Value::Num(Num::Int(Int128::from_i128(v))));
                off += 2;
            }
            'i' | 'I' | 'j' | 'J' | 'l' | 'L' => {
                let size = nsize.unwrap_or(4);
                let signed = matches!(c, 'i' | 'j' | 'l');
                let v = read_int(&data, off, size, endian, signed)?;
                out.push(Value::Num(Num::Int(Int128::from_i128(v))));
                off += size as i128;
            }
            'f' => {
                let b = read_bytes(&data, off, 4)?;
                let f = f32::from_bits(bytes_uint(b, endian) as u32) as f64;
                out.push(float_or_int(f));
                off += 4;
            }
            'd' | 'n' => {
                let b = read_bytes(&data, off, 8)?;
                let f = f64::from_bits(bytes_uint(b, endian) as u64);
                out.push(float_or_int(f));
                off += 8;
            }
            's' => {
                let size = nsize.unwrap_or(8);
                let ln = read_uint(&data, off, size, endian)? as i128;
                off += size as i128;
                let b = read_bytes(&data, off, ln)?;
                out.push(Value::string(&decode_latin1(b)));
                off += ln;
            }
            'z' => {
                let start = if off < 0 { 0usize } else { off as usize };
                let found = if off < 0 {
                    None
                } else {
                    data[start..]
                        .iter()
                        .position(|&x| x == 0)
                        .map(|p| p + start)
                };
                match found {
                    Some(e) => {
                        out.push(Value::string(&decode_latin1(&data[start..e])));
                        off = e as i128 + 1;
                    }
                    None => {
                        return Err(MvError::EnvKeyed(format!(
                            "string.unpack \"z\" unterminated at {}",
                            off
                        )))
                    }
                }
            }
            'c' => {
                let size = match nsize {
                    Some(s) => s,
                    None => return Err(MvError::Unsupported("string.unpack format 'c'".into())),
                };
                let b = read_bytes(&data, off, size as i128)?;
                out.push(Value::string(&decode_latin1(b)));
                off += size as i128;
            }
            _ => {
                return Err(MvError::Unsupported(format!(
                    "string.unpack format '{}'",
                    fmt
                )))
            }
        }
    }
    out.push(Value::Num(Num::Int(Int128::from_i128(off + 1))));
    Ok(out)
}

fn write_uint(out: &mut Vec<u8>, v: u128, size: usize, endian: Endian) {
    let mut bytes = vec![0u8; size];
    for (k, slot) in bytes.iter_mut().enumerate().take(size) {
        *slot = ((v >> (8 * k)) & 0xFF) as u8;
    }
    if endian == Endian::Big {
        bytes.reverse();
    }
    out.extend_from_slice(&bytes);
}

fn s_pack(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "string.pack", &args);
    }
    let fmt = str_of(&arg(&args, 0))?;
    let vals: Vec<Value> = if args.len() > 1 {
        args[1..].to_vec()
    } else {
        Vec::new()
    };
    let mut endian = Endian::Little;
    let mut out: Vec<u8> = Vec::new();
    let fc: Vec<char> = fmt.chars().collect();
    let mut i = 0usize;
    let mut vi = 0usize;
    while i < fc.len() {
        let c = fc[i];
        i += 1;
        if c == '<' || c == '=' {
            endian = Endian::Little;
            continue;
        }
        if c == '>' {
            endian = Endian::Big;
            continue;
        }
        if c == '!' || c == ' ' {
            continue;
        }
        let mut n = String::new();
        while i < fc.len() && fc[i].is_ascii_digit() {
            n.push(fc[i]);
            i += 1;
        }
        let nsize: Option<usize> = if n.is_empty() {
            None
        } else {
            n.parse::<usize>().ok()
        };
        let v = vals.get(vi).cloned().unwrap_or(Value::Nil);
        vi += 1;
        match c {
            'b' | 'B' | 'h' | 'H' | 'i' | 'I' | 'j' | 'J' | 'l' | 'L' => {
                let size = match c {
                    'b' | 'B' => 1,
                    'h' | 'H' => 2,
                    _ => nsize.unwrap_or(4),
                };
                if size == 0 || size > 16 {
                    return Err(MvError::Unsupported("string.pack integer size".into()));
                }
                let iv = as_int(&v)?;
                let bits = 8 * size;
                let mask: i128 = if bits >= 128 { -1 } else { (1i128 << bits) - 1 };
                write_uint(&mut out, (iv & mask) as u128, size, endian);
            }
            'f' => {
                let f = as_float(&v)? as f32;
                write_uint(&mut out, f.to_bits() as u128, 4, endian);
            }
            'd' | 'n' => {
                let f = as_float(&v)?;
                write_uint(&mut out, f.to_bits() as u128, 8, endian);
            }
            's' => {
                let size = nsize.unwrap_or(8);
                let b = latin1_bytes(&str_of(&v)?)?;
                if size < 16 && b.len() as u128 >= (1u128 << (8 * size)) {
                    return Err(MvError::Unsupported("string.pack length".into()));
                }
                write_uint(&mut out, b.len() as u128, size, endian);
                out.extend_from_slice(&b);
            }
            'z' => {
                let b = latin1_bytes(&str_of(&v)?)?;
                out.extend_from_slice(&b);
                out.push(0);
            }
            'c' => {
                let size = match nsize {
                    Some(s) => s,
                    None => return Err(MvError::Unsupported("string.pack format 'c'".into())),
                };
                let mut b = latin1_bytes(&str_of(&v)?)?;
                b.truncate(size);
                while b.len() < size {
                    b.push(0);
                }
                out.extend_from_slice(&b);
            }
            _ => {
                return Err(MvError::Unsupported(format!(
                    "string.pack format '{}'",
                    fmt
                )))
            }
        }
    }
    Ok(vec![Value::string(&decode_latin1(&out))])
}

fn signed_shift(n: u32) -> i64 {
    if n >= 0x8000_0000 {
        n as i64 - 0x1_0000_0000
    } else {
        n as i64
    }
}

fn shl32(x: u32, n: i64) -> u32 {
    if n < 0 {
        shr32(x, -n)
    } else if n >= 32 {
        0
    } else {
        ((x as u64) << n) as u32
    }
}

fn shr32(x: u32, n: i64) -> u32 {
    if n < 0 {
        shl32(x, -n)
    } else if n >= 32 {
        0
    } else {
        x >> n
    }
}

fn b32_band(a: &[u32]) -> u32 {
    let mut r: u32 = 0xFFFF_FFFF;
    for x in a {
        r &= *x;
    }
    r
}

fn b32_bor(a: &[u32]) -> u32 {
    let mut r: u32 = 0;
    for x in a {
        r |= *x;
    }
    r
}

fn b32_bxor(a: &[u32]) -> u32 {
    let mut r: u32 = 0;
    for x in a {
        r ^= *x;
    }
    r
}

fn b32_lshift(x: u32, n: u32) -> u32 {
    shl32(x, signed_shift(n))
}

fn b32_rshift(x: u32, n: u32) -> u32 {
    shr32(x, signed_shift(n))
}

fn b32_arshift(x: u32, n: u32) -> u32 {
    let s = signed_shift(n);
    let sx = if x >= 0x8000_0000 {
        x as i64 - 0x1_0000_0000
    } else {
        x as i64
    };
    if s < 0 {
        shl32(x, -s)
    } else if s >= 32 {
        if sx < 0 {
            0xFFFF_FFFF
        } else {
            0
        }
    } else {
        (sx >> s) as u32
    }
}

fn b32_lrotate(x: u32, n: u32) -> u32 {
    let r = (n % 32) as u32;
    if r == 0 {
        x
    } else {
        (x << r) | (x >> (32 - r))
    }
}

fn b32_rrotate(x: u32, n: u32) -> u32 {
    let r = (n % 32) as u32;
    if r == 0 {
        x
    } else {
        (x >> r) | (x << (32 - r))
    }
}

fn b32_extract(x: u32, f: u32, w: u32) -> u32 {
    if f >= 32 {
        return 0;
    }
    let w = w.min(32);
    if w == 0 {
        return 0;
    }
    let mask: u32 = if w >= 32 {
        0xFFFF_FFFF
    } else {
        (1u32 << w) - 1
    };
    (x >> f) & mask
}

fn b32_replace(x: u32, v: u32, f: u32, w: u32) -> u32 {
    if f >= 32 {
        return x;
    }
    let w = w.min(32 - f);
    if w == 0 {
        return x;
    }
    let mask: u32 = if w >= 32 {
        0xFFFF_FFFF
    } else {
        ((1u32 << w) - 1) << f
    };
    (x & !mask) | ((v << f) & mask)
}

fn b32_countlz(x: u32) -> u32 {
    x.leading_zeros()
}

fn b32_countrz(x: u32) -> u32 {
    x.trailing_zeros()
}

fn bitex_band(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.band", &args);
    }
    let mut list = Vec::new();
    for a in &args {
        list.push(as_u32(a)?);
    }
    Ok(vec![Value::int(b32_band(&list) as i128)])
}

// prostone - leakd.fr

fn bitex_bor(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.bor", &args);
    }
    let mut list = Vec::new();
    for a in &args {
        list.push(as_u32(a)?);
    }
    Ok(vec![Value::int(b32_bor(&list) as i128)])
}

fn bitex_bxor(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.bxor", &args);
    }
    let mut list = Vec::new();
    for a in &args {
        list.push(as_u32(a)?);
    }
    Ok(vec![Value::int(b32_bxor(&list) as i128)])
}

fn bitex_bnot(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.bnot", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    Ok(vec![Value::int((!x) as i128)])
}

fn bitex_lshift(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.lshift", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    let n = as_u32(&arg(&args, 1))?;
    Ok(vec![Value::int(b32_lshift(x, n) as i128)])
}

fn bitex_rshift(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.rshift", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    let n = as_u32(&arg(&args, 1))?;
    Ok(vec![Value::int(b32_rshift(x, n) as i128)])
}

fn bitex_arshift(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.arshift", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    let n = as_u32(&arg(&args, 1))?;
    Ok(vec![Value::int(b32_arshift(x, n) as i128)])
}

fn bitex_lrotate(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.lrotate", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    let n = as_u32(&arg(&args, 1))?;
    Ok(vec![Value::int(b32_lrotate(x, n) as i128)])
}

fn bitex_rrotate(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.rrotate", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    let n = as_u32(&arg(&args, 1))?;
    Ok(vec![Value::int(b32_rrotate(x, n) as i128)])
}

fn bitex_extract(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.extract", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    let f = as_u32(&arg(&args, 1))?;
    let w = match args.get(2) {
        None => 1,
        Some(v) => as_u32(v)?,
    };
    Ok(vec![Value::int(b32_extract(x, f, w) as i128)])
}

fn bitex_replace(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.replace", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    let v = as_u32(&arg(&args, 1))?;
    let f = as_u32(&arg(&args, 2))?;
    let w = match args.get(3) {
        None => 1,
        Some(v) => as_u32(v)?,
    };
    Ok(vec![Value::int(b32_replace(x, v, f, w) as i128)])
}

fn bitex_btest(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.btest", &args);
    }
    let mut list = Vec::new();
    for a in &args {
        list.push(as_u32(a)?);
    }
    Ok(vec![Value::Bool(b32_band(&list) != 0)])
}

fn bitex_countlz(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.countlz", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    Ok(vec![Value::int(b32_countlz(x) as i128)])
}

fn bitex_countrz(eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(eng, "bit32.countrz", &args);
    }
    let x = as_u32(&arg(&args, 0))?;
    Ok(vec![Value::int(b32_countrz(x) as i128)])
}

fn m_floor(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(_eng, "math.floor", &args);
    }
    let v = arg(&args, 0);
    let out = match &v {
        Value::Bool(_) => v.clone(),
        Value::Num(Num::Int(_)) => v.clone(),
        Value::Num(Num::Float(f)) => {
            if f.is_nan() || f.is_infinite() {
                v.clone()
            } else {
                Value::Num(Num::Int(Int128::from_i128(f.floor() as i128)))
            }
        }
        _ => {
            return Err(MvError::Unsupported(format!(
                "expected number, got {}",
                display(&v)
            )))
        }
    };
    Ok(vec![out])
}

fn m_ceil(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(_eng, "math.ceil", &args);
    }
    let v = arg(&args, 0);
    let out = match &v {
        Value::Bool(_) => v.clone(),
        Value::Num(Num::Int(_)) => v.clone(),
        Value::Num(Num::Float(f)) => {
            if f.is_nan() || f.is_infinite() {
                v.clone()
            } else {
                Value::Num(Num::Int(Int128::from_i128(f.ceil() as i128)))
            }
        }
        _ => {
            return Err(MvError::Unsupported(format!(
                "expected number, got {}",
                display(&v)
            )))
        }
    };
    Ok(vec![out])
}

fn m_abs(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(_eng, "math.abs", &args);
    }
    let v = arg(&args, 0);
    let out = match &v {
        Value::Bool(b) => Value::int(if *b { 1 } else { 0 }),
        Value::Num(Num::Int(i)) => Value::Num(Num::Int(i.saturating_abs())),
        Value::Num(Num::Float(f)) => Value::Float(f.abs()),
        _ => {
            return Err(MvError::Unsupported(format!(
                "expected number, got {}",
                display(&v)
            )))
        }
    };
    Ok(vec![out])
}

fn m_max(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(_eng, "math.max", &args);
    }
    if args.is_empty() {
        return Err(MvError::Unsupported("math.max without arguments".into()));
    }
    let mut best = args[0].clone();
    for v in &args[1..] {
        let gt = py_gt(v, &best)
            .ok_or_else(|| MvError::Unsupported("math.max on incomparable values".into()))?;
        if gt {
            best = v.clone();
        }
    }
    Ok(vec![best])
}

fn m_min(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(_eng, "math.min", &args);
    }
    if args.is_empty() {
        return Err(MvError::Unsupported("math.min without arguments".into()));
    }
    let mut best = args[0].clone();
    for v in &args[1..] {
        let lt = py_lt(v, &best)
            .ok_or_else(|| MvError::Unsupported("math.min on incomparable values".into()))?;
        if lt {
            best = v.clone();
        }
    }
    Ok(vec![best])
}

fn m_sqrt(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(_eng, "math.sqrt", &args);
    }
    let v = arg(&args, 0);
    let f = match &v {
        Value::Num(Num::Int(i)) => (*i).to_i128() as f64,
        Value::Num(Num::Float(f)) => *f,
        Value::Bool(b) => {
            if *b {
                1.0
            } else {
                0.0
            }
        }
        _ => {
            return Err(MvError::Unsupported(format!(
                "expected number, got {}",
                display(&v)
            )))
        }
    };
    if f < 0.0 {
        return Err(MvError::Unsupported("math domain error".into()));
    }
    Ok(vec![Value::Float(f.sqrt())])
}

fn m_fmod(_eng: &mut Engine, args: Vec<Value>) -> Res<Vec<Value>> {
    if any_sym(&args) {
        return pure_sym_call(_eng, "math.fmod", &args);
    }
    let av = arg(&args, 0);
    let bv = arg(&args, 1);
    let a = match &av {
        Value::Num(Num::Int(i)) => (*i).to_i128() as f64,
        Value::Num(Num::Float(f)) => *f,
        Value::Bool(b) => {
            if *b {
                1.0
            } else {
                0.0
            }
        }
        _ => {
            return Err(MvError::Unsupported(format!(
                "expected number, got {}",
                display(&av)
            )))
        }
    };
    let b = match &bv {
        Value::Num(Num::Int(i)) => (*i).to_i128() as f64,
        Value::Num(Num::Float(f)) => *f,
        Value::Bool(b) => {
            if *b {
                1.0
            } else {
                0.0
            }
        }
        _ => {
            return Err(MvError::Unsupported(format!(
                "expected number, got {}",
                display(&bv)
            )))
        }
    };
    if b == 0.0 || (a.is_infinite() && b.is_finite()) {
        return Err(MvError::Unsupported("math domain error".into()));
    }
    Ok(vec![Value::Float(a % b)])
}

const BUILTIN_NAMES: &[(&str, BuiltinFn)] = &[
    ("select", b_select),
    ("type", b_type),
    ("typeof", b_type),
    ("setmetatable", b_setmetatable),
    ("getmetatable", b_getmetatable),
    ("rawget", b_rawget),
    ("rawset", b_rawset),
    ("rawequal", b_rawequal),
    ("rawlen", b_rawlen),
    ("next", b_next),
    ("pairs", b_pairs),
    ("ipairs", b_ipairs),
    ("__ipairs_iter", b_ipairs_iter),
    ("tostring", b_tostring),
    ("tonumber", b_tonumber),
    ("error", b_error),
    ("assert", b_assert),
    ("pcall", b_pcall),
    ("unpack", b_unpack),
    ("table.unpack", b_unpack),
    ("table.pack", b_table_pack),
    ("table.create", b_table_create),
    ("table.move", b_table_move),
    ("table.insert", b_table_insert),
    ("table.remove", b_table_remove),
    ("table.concat", b_table_concat),
    ("table.clear", b_table_clear),
    ("string.byte", s_byte),
    ("string.char", s_char),
    ("string.sub", s_sub),
    ("string.rep", s_rep),
    ("string.len", s_len),
    ("string.lower", s_lower),
    ("string.upper", s_upper),
    ("string.reverse", s_reverse),
    ("string.gmatch", s_gmatch),
    ("string.gsub", s_gsub),
    ("string.unpack", s_unpack),
    ("string.pack", s_pack),
    ("string.find", s_find),
    ("string.format", s_format),
    ("bit32.band", bitex_band),
    ("bit32.bor", bitex_bor),
    ("bit32.bxor", bitex_bxor),
    ("bit32.bnot", bitex_bnot),
    ("bit32.lshift", bitex_lshift),
    ("bit32.rshift", bitex_rshift),
    ("bit32.arshift", bitex_arshift),
    ("bit32.lrotate", bitex_lrotate),
    ("bit32.rrotate", bitex_rrotate),
    ("bit32.extract", bitex_extract),
    ("bit32.replace", bitex_replace),
    ("bit32.btest", bitex_btest),
    ("bit32.countlz", bitex_countlz),
    ("bit32.countrz", bitex_countrz),
    ("math.floor", m_floor),
    ("math.ceil", m_ceil),
    ("math.abs", m_abs),
    ("math.max", m_max),
    ("math.min", m_min),
    ("math.sqrt", m_sqrt),
    ("math.fmod", m_fmod),
];

pub fn make_globals(eng: &mut Engine) -> Value {
    let g = HTable::new_rc(None, None);
    eng.builtins.clear();
    let mut libs: Vec<(String, Rc<RefCell<HTable>>)> = Vec::new();
    for (name, f) in BUILTIN_NAMES {
        eng.builtins.insert((*name).to_string(), *f);
        if let Some((lib, fname)) = name.split_once('.') {
            let tab = match libs.iter().find(|(l, _)| l == lib) {
                Some((_, t)) => t.clone(),
                None => {
                    let t = HTable::new_rc(None, None);
                    libs.push((lib.to_string(), t.clone()));
                    t
                }
            };
            tab.borrow_mut().hash.set(key(fname), builtin(name));
        } else {
            g.borrow_mut().hash.set(key(name), builtin(name));
        }
    }
    for (lib, tab) in &libs {
        g.borrow_mut().hash.set(key(lib), Value::Table(tab.clone()));
    }
    if let Some((_, math)) = libs.iter().find(|(l, _)| l == "math") {
        math.borrow_mut()
            .hash
            .set(key("huge"), Value::Float(f64::INFINITY));
        math.borrow_mut()
            .hash
            .set(key("pi"), Value::Float(std::f64::consts::PI));
    }
    let sm = HTable::new_rc(None, None);
    if let Some((_, string)) = libs.iter().find(|(l, _)| l == "string") {
        sm.borrow_mut()
            .hash
            .set(key("__index"), Value::Table(string.clone()));
    }
    eng.string_meta = Value::Table(sm);
    for (i, f) in GMATCH_FNS.iter().enumerate() {
        eng.builtins.insert(gmatch_slot_name(i), *f);
    }
    eng.builtins
        .insert("__gmatch_iter".to_string(), b_gmatch_iter_direct);
    GMATCH.with(|g| {
        let mut slots = g.borrow_mut();
        slots.clear();
        for _ in 0..GMATCH_SLOTS {
            slots.push(None);
        }
    });
    Value::Table(g)
}

// Made by prostone - leakd.fr
