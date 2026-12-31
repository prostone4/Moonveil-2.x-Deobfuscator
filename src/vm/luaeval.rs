// LeakD deobfuscator - leakd.fr

use crate::common::error::{MvError, Res};
use crate::common::py::{py_repr_float, Int128, Num};
use crate::syntax::ast::{Kind, Node};
use crate::vm::value::Value;

pub fn truthy(v: &Value) -> bool {
    v.truthy()
}

pub fn is_num(v: &Value) -> bool {
    matches!(v, Value::Num(_))
}

pub fn lua_tonumber(s: &str) -> Option<Num> {
    let t = s.trim_matches(|c| matches!(c, ' ' | '\t' | '\n' | '\r' | '\u{c}' | '\u{b}'));
    let tl = t.to_lowercase();
    let mut neg = false;
    let mut body: &str = &tl;
    if let Some(rest) = body.strip_prefix('-') {
        neg = true;
        body = rest;
    } else if let Some(rest) = body.strip_prefix('+') {
        body = rest;
    }
    if let Some(hex) = body.strip_prefix("0x") {
        if body.contains('.') || body.contains('p') {
            let v = crate::common::py::parse_hex_float(body).ok()?;
            return Some(Num::Float(if neg { -v } else { v }));
        }
        let clean = hex.replace('_', "");
        match i128::from_str_radix(&clean, 16) {
            Ok(v) => {
                return Some(Num::Int(if neg {
                    Int128::from_i128(-v)
                } else {
                    Int128::from_i128(v)
                }))
            }
            Err(_) => return None,
        }
    }
    if body.is_empty() || body == "inf" || body == "infinity" || body == "nan" {
        return None;
    }
    let f: f64 = body.replace('_', "").parse().ok()?;
    if f.fract() == 0.0 && !body.contains('e') && !body.contains('E') && !body.contains('.') {
        if let Ok(i) = body.replace('_', "").parse::<i128>() {
            return Some(Num::Int(if neg {
                Int128::from_i128(-i)
            } else {
                Int128::from_i128(i)
            }));
        }
    }
    Some(Num::Float(if neg { -f } else { f }))
}

pub fn num_norm(v: f64) -> Value {
    if v.fract() == 0.0 && v.is_finite() && v.abs() < 9007199254740992.0 {
        if v == 0.0 && v.is_sign_negative() {
            return Value::Float(v);
        }
        return Value::Num(Num::Int(Int128::from_i128(v as i128)));
    }
    Value::Float(v)
}

pub fn to_float_div(a: f64, b: f64) -> f64 {
    if b == 0.0 {
        if a == 0.0 || a.is_nan() {
            return f64::NAN;
        }
        return a.signum() * f64::INFINITY * if b.is_sign_negative() { -1.0 } else { 1.0 };
    }
    a / b
}

fn add(a: Num, b: Num) -> Option<Num> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x.checked_add(y).map(Num::Int),
        (x, y) => Some(Num::Float(x.as_f64() + y.as_f64())),
    }
}
fn sub(a: Num, b: Num) -> Option<Num> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x.checked_sub(y).map(Num::Int),
        (x, y) => Some(Num::Float(x.as_f64() - y.as_f64())),
    }
}
fn mul(a: Num, b: Num) -> Option<Num> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x.checked_mul(y).map(Num::Int),
        (x, y) => Some(Num::Float(x.as_f64() * y.as_f64())),
    }
}

pub fn arith(op: &str, a: &Value, b: &Value) -> Res<Value> {
    let av = match a.as_num() {
        Some(n) => n,
        None => match a.as_str().and_then(lua_tonumber) {
            Some(n) => n,
            None => return Err(MvError::NotConst),
        },
    };
    let bv = match b.as_num() {
        Some(n) => n,
        None => match b.as_str().and_then(lua_tonumber) {
            Some(n) => n,
            None => return Err(MvError::NotConst),
        },
    };
    let r: Value = match op {
        "+" => match add(av, bv) {
            Some(n) => Value::Num(n),
            None => return Err(MvError::NotConst),
        },
        "-" => match sub(av, bv) {
            Some(n) => Value::Num(n),
            None => return Err(MvError::NotConst),
        },
        "*" => match mul(av, bv) {
            Some(n) => Value::Num(n),
            None => return Err(MvError::NotConst),
        },
        "/" => Value::Float(to_float_div(av.as_f64(), bv.as_f64())),
        "%" => {
            if bv.is_zero() {
                Value::Float(f64::NAN)
            } else {
                let fa = av.as_f64();
                let fb = bv.as_f64();
                if fb.is_infinite() {
                    if fa.is_infinite() || fa.is_nan() {
                        Value::Float(f64::NAN)
                    } else if (fa >= 0.0) == (fb > 0.0) {
                        Value::Float(fa)
                    } else {
                        Value::Float(fb)
                    }
                } else {
                    Value::Float(fa - (fa / fb).floor() * fb)
                }
            }
        }
        "//" => {
            if bv.is_zero() {
                Value::Float(to_float_div(av.as_f64(), bv.as_f64()))
            } else {
                let r = (av.as_f64() / bv.as_f64()).floor();
                if r.is_finite() && r.abs() < 1.7e38 {
                    Value::Num(Num::Int(Int128::from_i128(r as i128)))
                } else {
                    Value::Float(r)
                }
            }
        }
        "^" => {
            let fa = av.as_f64();
            let fb = bv.as_f64();
            if fa == 0.0 && fb < 0.0 {
                return Err(MvError::NotConst);
            }
            if fa < 0.0 && fb.fract() != 0.0 && fb.is_finite() {
                return Err(MvError::NotConst);
            }
            let r = fa.powf(fb);
            if r.is_infinite() && fa.is_finite() && fb.is_finite() {
                return Err(MvError::NotConst);
            }
            Value::Float(r)
        }
        _ => return Err(MvError::NotConst),
    };
    Ok(post(r))
}

fn post(r: Value) -> Value {
    match r {
        Value::Num(Num::Float(f)) => {
            if f.is_infinite() || f.is_nan() {
                Value::Num(Num::Float(f))
            } else {
                num_norm(f)
            }
        }
        Value::Num(Num::Int(i)) => {
            if i.unsigned_abs() >= (1u128 << 53) {
                Value::Num(Num::Float((i).to_i128() as f64))
            } else {
                Value::Num(Num::Int(i))
            }
        }
        other => other,
    }
}

pub fn lua_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Num(Num::Int(x)), Value::Num(Num::Int(y))) => x == y,
        (Value::Num(x), Value::Num(y)) => x.as_f64() == y.as_f64(),
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Nil, Value::Nil) => true,
        (Value::Table(_), Value::Table(_))
        | (Value::Func(_), Value::Func(_))
        | (Value::Closure(_), Value::Closure(_)) => crate::vm::value::same_obj(a, b),
        _ => false,
    }
}

fn bytes_cmp(a: &str, b: &str) -> std::cmp::Ordering {
    let mut x = a.chars().map(|c| c as u32 as u8);
    let mut y = b.chars().map(|c| c as u32 as u8);
    loop {
        match (x.next(), y.next()) {
            (None, None) => return std::cmp::Ordering::Equal,
            (None, Some(_)) => return std::cmp::Ordering::Less,
            (Some(_), None) => return std::cmp::Ordering::Greater,
            (Some(p), Some(q)) => match p.cmp(&q) {
                std::cmp::Ordering::Equal => {}
                o => return o,
            },
        }
    }
}

pub fn lua_lt(a: &Value, b: &Value) -> Res<bool> {
    match (a, b) {
        (Value::Num(x), Value::Num(y)) => Ok(x.as_f64() < y.as_f64()),
        (Value::Str(x), Value::Str(y)) => Ok(bytes_cmp(x, y) == std::cmp::Ordering::Less),
        _ => Err(MvError::NotConst),
    }
}

pub fn lua_le(a: &Value, b: &Value) -> Res<bool> {
    match (a, b) {
        (Value::Num(x), Value::Num(y)) => Ok(x.as_f64() <= y.as_f64()),
        (Value::Str(x), Value::Str(y)) => Ok(bytes_cmp(x, y) != std::cmp::Ordering::Greater),
        _ => Err(MvError::NotConst),
    }
}

pub fn num_to_str(v: &Num) -> String {
    match v {
        Num::Int(i) => i.to_string(),
        Num::Float(f) => {
            if f.is_nan() {
                return "nan".to_string();
            }
            if *f == f64::INFINITY {
                return "inf".to_string();
            }
            if *f == f64::NEG_INFINITY {
                return "-inf".to_string();
            }
            if f.fract() == 0.0 && f.abs() < 1e16 {
                if *f == 0.0 && f.is_sign_negative() {
                    return "-0".to_string();
                }
                return (*f as i64).to_string();
            }
            py_repr_float(*f)
        }
    }
}

fn tostr_value(v: &Value) -> Res<String> {
    match v {
        Value::Str(s) => Ok(s.to_string()),
        Value::Num(n) => Ok(num_to_str(n)),
        _ => Err(MvError::NotConst),
    }
}

pub fn concat(a: &Value, b: &Value) -> Res<Value> {
    let mut out = tostr_value(a)?;
    out.push_str(&tostr_value(b)?);
    Ok(Value::Str(out.into()))
}

pub fn binop(op: &str, a: &Value, b: &Value) -> Res<Value> {
    match op {
        "+" | "-" | "*" | "/" | "%" | "^" | "//" => arith(op, a, b),
        ".." => concat(a, b),
        "==" => Ok(Value::Bool(lua_eq(a, b))),
        "~=" => Ok(Value::Bool(!lua_eq(a, b))),
        "<" => lua_lt(a, b).map(Value::Bool),
        ">" => lua_lt(b, a).map(Value::Bool),
        "<=" => lua_le(a, b).map(Value::Bool),
        ">=" => lua_le(b, a).map(Value::Bool),
        _ => Err(MvError::NotConst),
    }
}

pub fn unop(op: &str, a: &Value) -> Res<Value> {
    match op {
        "not" => Ok(Value::Bool(!truthy(a))),
        "-" => match a {
            Value::Num(Num::Int(i)) => {
                if *i == 0 {
                    Ok(Value::Float(-0.0))
                } else {
                    Ok(Value::Num(Num::Int(-*i)))
                }
            }
            Value::Num(Num::Float(f)) => Ok(Value::Float(-f)),
            _ => match a.as_str().and_then(lua_tonumber) {
                Some(Num::Int(i)) => Ok(Value::Num(Num::Int(-i))),
                Some(Num::Float(f)) => Ok(Value::Float(-f)),
                None => Err(MvError::NotConst),
            },
        },
        "#" => match a {
            Value::Str(s) => Ok(Value::Num(Num::Int(Int128::from_i128(
                s.chars().count() as i128
            )))),
            _ => Err(MvError::NotConst),
        },
        _ => Err(MvError::NotConst),
    }
}

pub fn const_eval(e: &Node, lookup: &mut dyn FnMut(&Node) -> Res<Value>) -> Res<Value> {
    match &*e.k() {
        Kind::Number(n) => Ok(Value::Num(n.to_num())),
        Kind::Str(s) => Ok(Value::Str(s.clone())),
        Kind::Nil => Ok(Value::Nil),
        Kind::TrueE => Ok(Value::Bool(true)),
        Kind::FalseE => Ok(Value::Bool(false)),
        Kind::Name { .. } => lookup(e),
        Kind::Paren { expr } => const_eval(expr, lookup),
        Kind::BinOp { op, left, right } => {
            if *op == "and" {
                let a = const_eval(left, lookup)?;
                return if truthy(&a) {
                    const_eval(right, lookup)
                } else {
                    Ok(a)
                };
            }
            if *op == "or" {
                let a = const_eval(left, lookup)?;
                return if truthy(&a) {
                    Ok(a)
                } else {
                    const_eval(right, lookup)
                };
            }
            let a = const_eval(left, lookup)?;
            let b = const_eval(right, lookup)?;
            binop(op.as_str(), &a, &b)
        }
        Kind::UnOp { op, operand } => {
            let a = const_eval(operand, lookup)?;
            unop(op.as_str(), &a)
        }
        _ => Err(MvError::NotConst),
    }
}

// LeakD | leakd.fr
