// prostone @ leakd.fr

use std::collections::{HashMap, HashSet};

use crate::common::error::MvError;
use crate::common::py::{format_number, Int128, Num};
use crate::ir::var::{same_var, var_id};
use crate::loading::loader::Sample;
use crate::syntax::ast::*;
use crate::syntax::scope::resolve;
use crate::vm::runtime::{deser, run_luau, SerVal, DEFAULT_TIMEOUT};

#[derive(Clone, Debug, PartialEq)]
pub enum ConstantError {
    NonConstantArgument(String),
    DecoderFailed {
        site: String,
        msg: String,
    },
    CountMismatch {
        got: usize,
        want: usize,
    },
    InconsistentKey {
        key: String,
        old: String,
        new: String,
    },
}

impl std::fmt::Display for ConstantError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConstantError::NonConstantArgument(name) => {
                write!(f, "non-constant argument {}", name)
            }
            ConstantError::DecoderFailed { site, msg } => {
                write!(f, "decoder failed for site {}: {}", site, msg)
            }
            ConstantError::CountMismatch { got, want } => {
                write!(f, "decoded {} of {} sites", got, want)
            }
            ConstantError::InconsistentKey { key, old, new } => {
                write!(f, "inconsistent cache key {}: {} vs {}", key, old, new)
            }
        }
    }
}

impl std::error::Error for ConstantError {}

impl From<ConstantError> for MvError {
    fn from(e: ConstantError) -> MvError {
        MvError::Constant(e.to_string())
    }
}

pub type ObjVars = HashSet<u64>;

pub fn object_vars(sample: &Sample) -> ObjVars {
    let mut vs = ObjVars::new();
    for e in sample.elements.iter().chain(sample.named.values()) {
        if let Kind::Function(f) = &*e.k() {
            if !f.params.is_empty() {
                if let Some(p) = f.pvars.as_ref().and_then(|p| p.first()) {
                    vs.insert(var_id(p));
                }
            }
        }
    }
    vs
}

pub fn is_obj(e: &Node, objvars: &ObjVars) -> bool {
    match &*e.k() {
        Kind::Name { var: Some(v), .. } => objvars.contains(&var_id(v)),
        _ => false,
    }
}

fn num_eq(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x == y,
        (Num::Float(x), Num::Float(y)) => x == y,
        (Num::Int(x), Num::Float(y)) => int_float_eq((x).to_i128(), y),
        (Num::Float(x), Num::Int(y)) => int_float_eq((y).to_i128(), x),
    }
}

fn int_float_eq(i: i128, f: f64) -> bool {
    if !f.is_finite() || f.fract() != 0.0 {
        return false;
    }
    const TWO_POW_127: f64 = 170141183460469231731687303715884105728.0;
    if !(f >= -TWO_POW_127 && f < TWO_POW_127) {
        return false;
    }
    f as i128 == i
}

pub fn match_site(e: &Node, objvars: &ObjVars) -> Option<Node> {
    let (op, left, right) = match &*e.k() {
        Kind::BinOp { op, left, right } => (*op, left.clone(), right.clone()),
        _ => return None,
    };
    if op != "or" {
        return None;
    }
    let r = match &*right.k() {
        Kind::Paren { expr } => expr.clone(),
        _ => right.clone(),
    };
    let (l_obj, l_key) = match &*left.k() {
        Kind::Index { obj, key } if matches!(&*key.k(), Kind::Number(_)) => {
            (obj.clone(), key.clone())
        }
        _ => return None,
    };
    let l_num = match &*l_key.k() {
        Kind::Number(n) => n.to_num(),
        _ => return None,
    };
    let (lo_obj, lo_key) = match &*l_obj.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    if !is_obj(&lo_obj, objvars) {
        return None;
    }
    if !matches!(&*lo_key.k(), Kind::Str(_)) {
        return None;
    }
    let (r_obj, r_args) = match &*r.k() {
        Kind::Method(d) if !d.args.is_empty() => (d.obj.clone(), d.args.clone()),
        _ => return None,
    };
    if !is_obj(&r_obj, objvars) {
        return None;
    }
    let l_var = match &*lo_obj.k() {
        Kind::Name { var: Some(v), .. } => v.clone(),
        _ => return None,
    };
    let r_var = match &*r_obj.k() {
        Kind::Name { var: Some(v), .. } => v.clone(),
        _ => return None,
    };
    if !same_var(&l_var, &r_var) {
        return None;
    }
    let last = match r_args.last() {
        Some(a) => a.clone(),
        None => return None,
    };
    let ok = match &*last.k() {
        Kind::Number(n) => num_eq(n.to_num(), l_num),
        Kind::UnOp { op, operand } if *op == "-" => match &*operand.k() {
            Kind::Number(n) => num_eq(n.to_num().negate(), l_num),
            _ => false,
        },
        _ => false,
    };
    if !ok {
        return None;
    }
    Some(r)
}

pub fn to_harness(e: &Node, objvars: &ObjVars) -> Result<String, ConstantError> {
    let e2 = fresh_copy(e);
    let mut err: Option<ConstantError> = None;
    let mut rename = |n: &Node| -> Option<Node> {
        if let Kind::Name { name, var } = &*n.k() {
            if let Some(v) = var {
                if objvars.contains(&var_id(v)) {
                    return Some(Name("__O", None));
                }
            }
            if err.is_none() {
                err = Some(ConstantError::NonConstantArgument(name.to_string()));
            }
        }
        None
    };
    let out = rewrite_expr(&e2, &mut rename);
    if let Some(e) = err {
        return Err(e);
    }
    Ok(expr_to_source(&out))
}

fn reassoc(n: &Node, objvars: &ObjVars) -> Option<Node> {
    let (op, left, right) = match &*n.k() {
        Kind::BinOp { op, left, right } => (*op, left.clone(), right.clone()),
        _ => return None,
    };
    if op != "or" {
        return None;
    }
    let (lop, lleft, lright) = match &*left.k() {
        Kind::BinOp { op, left, right } => (*op, left.clone(), right.clone()),
        _ => return None,
    };
    if lop != "or" {
        return None;
    }
    let probe = BinOp("or", lright.clone(), right.clone());
    if match_site(&probe, objvars).is_none() {
        return None;
    }
    Some(BinOp("or", lleft, BinOp("or", lright, right)))
}

struct Site {
    node: Node,
    method: Node,
}

fn collect_sites(node: &Node, objvars: &ObjVars, sites: &mut Vec<Site>) {
    let children: Vec<Node> = {
        let k = node.k();
        match &*k {
            Kind::Table(fields) => {
                let mut out = Vec::new();
                for Field(kind, key, value) in fields {
                    if *kind == FieldKind::Expr {
                        if let Some(key) = key {
                            out.push(key.clone());
                        }
                    }
                    out.push(value.clone());
                }
                out
            }
            Kind::FunctionStat { target, func, .. } => {
                let mut out = vec![target.clone()];
                if let Kind::Function(f) = &*func.k() {
                    out.extend(f.body.iter().cloned());
                }
                out
            }
            Kind::LocalFunction(s) => match &*s.func.k() {
                Kind::Function(f) => f.body.clone(),
                _ => Vec::new(),
            },
            Kind::Function(f) => f.body.clone(),
            Kind::BinOp { left, right, .. } => vec![left.clone(), right.clone()],
            Kind::UnOp { operand, .. } => vec![operand.clone()],
            Kind::Index { obj, key } => vec![obj.clone(), key.clone()],
            Kind::Call { func, args } => {
                let mut out = vec![func.clone()];
                out.extend(args.iter().cloned());
                out
            }
            Kind::Method(d) => {
                let MethodData { obj, args, .. } = &**d;
                let mut out = vec![obj.clone()];
                out.extend(args.iter().cloned());
                out
            }
            Kind::Paren { expr } => vec![expr.clone()],
            Kind::IfExpr(d) => {
                let IfExprData {
                    conds,
                    values,
                    orelse,
                } = &**d;
                let mut out = conds.clone();
                out.extend(values.iter().cloned());
                out.push(orelse.clone());
                out
            }
            Kind::Local(l) => l.exprs.clone(),
            Kind::Assign { targets, exprs } => {
                let mut out = (**exprs).clone();
                out.extend(targets.iter().cloned());
                out
            }
            Kind::CompoundAssign { expr, target, .. } => vec![expr.clone(), target.clone()],
            Kind::CallStat { call } => vec![call.clone()],
            Kind::Do { body } => body.clone(),
            Kind::While { cond, body } => {
                let mut out = vec![cond.clone()];
                out.extend(body.iter().cloned());
                out
            }
            Kind::Repeat { body, cond } => {
                let mut out = body.as_ref().clone();
                out.push(cond.clone());
                out
            }
            Kind::If(s) => {
                let mut out = s.tests.clone();
                for b in &s.blocks {
                    out.extend(b.iter().cloned());
                }
                if let Some(o) = &s.orelse {
                    out.extend(o.iter().cloned());
                }
                out
            }
            Kind::NumFor(s) => {
                let mut out = vec![s.start.clone(), s.stop.clone()];
                if let Some(st) = &s.step {
                    out.push(st.clone());
                }
                out.extend(s.body.iter().cloned());
                out
            }
            Kind::GenFor(s) => {
                let mut out = s.exprs.clone();
                out.extend(s.body.iter().cloned());
                out
            }
            Kind::Return { exprs } => exprs.clone(),
            _ => Vec::new(),
        }
    };
    for c in &children {
        collect_sites(c, objvars, sites);
    }
    if matches!(&*node.k(), Kind::BinOp { .. }) {
        if let Some(method) = match_site(node, objvars) {
            sites.push(Site {
                node: node.clone(),
                method,
            });
        }
    }
}

pub fn decode_constants(sample: &mut Sample) -> Result<(), MvError> {
    resolve(&sample.ast);
    let objvars = object_vars(sample);

    {
        let mut reassoc_fn = |n: &Node| reassoc(n, &objvars);
        for el in sample.elements.iter_mut() {
            let cur = el.clone();
            *el = rewrite_expr(&cur, &mut reassoc_fn);
        }
        for k in sorted_keys(&sample.named) {
            let cur = match sample.named.get(&k) {
                Some(n) => n.clone(),
                None => continue,
            };
            let new = rewrite_expr(&cur, &mut reassoc_fn);
            if let Some(slot) = sample.named.get_mut(&k) {
                *slot = new;
            }
        }
    }

    let mut sites: Vec<Site> = Vec::new();
    for el in sample.elements.iter() {
        collect_sites(el, &objvars, &mut sites);
    }
    for k in sorted_keys(&sample.named) {
        if let Some(el) = sample.named.get(&k) {
            collect_sites(el, &objvars, &mut sites);
        }
    }

    let mut lines: Vec<String> = Vec::new();
    lines.push(sample.harness_prefix());
    lines.push("local __R = nil".to_string());
    lines.push(
        "local function __ev(i, f) local ok, v = pcall(f) if ok then print(i, __ser(v)) else print(i, \"E\" .. tostring(v)) end end"
            .to_string(),
    );
    for (i, site) in sites.iter().enumerate() {
        let (cf, key) = site_key(&site.node);
        let harness = to_harness(&site.method, &objvars)?;
        lines.push(format!(
            "__ev({}, function() __O.{}[{}] = nil return {} end)",
            i,
            cf,
            format_number(&key),
            harness
        ));
    }
    let code = lines.join("\n") + "\n";
    let out = run_luau(&code, DEFAULT_TIMEOUT).map_err(|e| MvError::Runtime(e.to_string()))?;

    let mut values: HashMap<i64, SerVal> = HashMap::new();
    for line in py_splitlines(&out) {
        if !line.contains('\t') {
            continue;
        }
        let (i_s, tok) = match line.split_once('\t') {
            Some(pair) => pair,
            None => continue,
        };
        if let Some(msg) = tok.strip_prefix('E') {
            return Err(ConstantError::DecoderFailed {
                site: i_s.to_string(),
                msg: msg.to_string(),
            }
            .into());
        }
        let i: i64 = match i_s.trim().parse() {
            Ok(i) => i,
            Err(_) => {
                return Err(MvError::Msg(format!(
                    "invalid literal for int() with base 10: {}",
                    py_repr_str(i_s)
                )))
            }
        };
        values.insert(i, deser(tok));
    }
    if values.len() != sites.len() {
        return Err(ConstantError::CountMismatch {
            got: values.len(),
            want: sites.len(),
        }
        .into());
    }
    let mut bykey: HashMap<(String, KeyNum), SerVal> = HashMap::new();
    for (i, site) in sites.iter().enumerate() {
        let (cf, key) = site_key(&site.node);
        let v = match values.get(&(i as i64)) {
            Some(v) => v.clone(),
            None => return Err(MvError::Msg(format!("KeyError: {}", i))),
        };
        let k = (cf.clone(), key_num(key));
        if let Some(old) = bykey.get(&k) {
            if !same_value(old, &v) {
                return Err(ConstantError::InconsistentKey {
                    key: format!("({}, {})", py_repr_str(&cf), key.py_repr()),
                    old: py_repr_ser(old),
                    new: py_repr_ser(&v),
                }
                .into());
            }
        }
        bykey.insert(k, v);
    }
    let mut repl: HashMap<u64, SerVal> = HashMap::new();
    for (i, site) in sites.iter().enumerate() {
        if let Some(v) = values.get(&(i as i64)) {
            repl.insert(site.node.id, v.clone());
        }
    }

    let mut conv_err: Option<MvError> = None;
    {
        let mut replace = |n: &Node| -> Option<Node> {
            match repl.get(&n.id) {
                Some(v) => match const_node(v) {
                    Ok(node) => Some(node),
                    Err(e) => {
                        if conv_err.is_none() {
                            conv_err = Some(e);
                        }
                        None
                    }
                },
                None => None,
            }
        };
        for el in sample.elements.iter_mut() {
            let cur = el.clone();
            *el = rewrite_expr(&cur, &mut replace);
        }
        for k in sorted_keys(&sample.named) {
            let cur = match sample.named.get(&k) {
                Some(n) => n.clone(),
                None => continue,
            };
            let new = rewrite_expr(&cur, &mut replace);
            if let Some(slot) = sample.named.get_mut(&k) {
                *slot = new;
            }
        }
    }
    if let Some(e) = conv_err {
        return Err(e);
    }
    let field_index: Vec<(String, i64)> = sample
        .field_index
        .iter()
        .map(|(k, i)| (k.clone(), *i))
        .collect();
    for (k, i) in field_index {
        let idx = i - 1;
        if idx >= 0 {
            if let Some(el) = sample.elements.get(idx as usize) {
                sample.fields.insert(k, el.clone());
            }
        }
    }
    let named: Vec<(String, Node)> = sample
        .named
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    for (k, v) in named {
        sample.fields.insert(k, v);
    }
    Ok(())
}

// By LeakD - leakd.fr

fn sorted_keys(map: &HashMap<String, Node>) -> Vec<String> {
    let mut keys: Vec<String> = map.keys().cloned().collect();
    keys.sort();
    keys
}

fn site_key(site: &Node) -> (String, Num) {
    let (left, _right) = match &*site.k() {
        Kind::BinOp { left, right, .. } => (left.clone(), right.clone()),
        _ => unreachable!("site is not a BinOp"),
    };
    let (l_obj, l_key) = match &*left.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => unreachable!("site left is not an Index"),
    };
    let cf = match &*l_obj.k() {
        Kind::Index { key, .. } => match &*key.k() {
            Kind::Str(s) => s.to_string(),
            _ => unreachable!("cache field is not a String"),
        },
        _ => unreachable!("site cache is not an Index"),
    };
    let key = match &*l_key.k() {
        Kind::Number(n) => n.to_num(),
        _ => unreachable!("site key is not a Number"),
    };
    (cf, key)
}

fn const_node(v: &SerVal) -> Result<Node, MvError> {
    Ok(match v {
        SerVal::Nil => Nil(),
        SerVal::Bool(true) => TrueE(),
        SerVal::Bool(false) => FalseE(),
        SerVal::Str(s) => String(s),
        SerVal::Int(i) => Number(Num::Int(Int128::from_i128(*i))),
        SerVal::Float(f) => Number(Num::Float(*f)),
        SerVal::Opaque(_) => return Err(MvError::Msg(py_repr_ser(v))),
    })
}

pub fn same_value(a: &SerVal, b: &SerVal) -> bool {
    if let (SerVal::Float(x), SerVal::Float(y)) = (a, b) {
        if x.is_nan() && y.is_nan() {
            return true;
        }
    }
    let same_type = match (a, b) {
        (SerVal::Nil, SerVal::Nil) => true,
        (SerVal::Bool(x), SerVal::Bool(y)) => x == y,
        (SerVal::Int(x), SerVal::Int(y)) => x == y,
        (SerVal::Float(x), SerVal::Float(y)) => x == y,
        (SerVal::Str(x), SerVal::Str(y)) => x == y,
        (SerVal::Opaque(x), SerVal::Opaque(y)) => x == y,
        _ => false,
    };
    if same_type {
        return true;
    }
    match (a, b) {
        (SerVal::Bool(x), SerVal::Bool(y)) => x == y,
        (SerVal::Bool(x), SerVal::Int(y)) | (SerVal::Int(y), SerVal::Bool(x)) => (*x as i128) == *y,
        (SerVal::Bool(x), SerVal::Float(y)) | (SerVal::Float(y), SerVal::Bool(x)) => {
            (*x as u8 as f64) == *y
        }
        (SerVal::Int(x), SerVal::Int(y)) => x == y,
        (SerVal::Int(x), SerVal::Float(y)) => int_float_eq(*x, *y),
        (SerVal::Float(x), SerVal::Int(y)) => int_float_eq(*y, *x),
        (SerVal::Float(x), SerVal::Float(y)) => x == y,
        _ => false,
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum KeyNum {
    Int(i128),
    Float(u64),
}

fn key_num(n: Num) -> KeyNum {
    match n {
        Num::Int(i) => KeyNum::Int((i).to_i128()),
        Num::Float(f) => {
            if f.is_finite() && f.fract() == 0.0 {
                let i = f as i128;
                if i as f64 == f {
                    return KeyNum::Int(i);
                }
            }
            KeyNum::Float(if f == 0.0 { 0 } else { f.to_bits() })
        }
    }
}

fn py_splitlines(s: &str) -> Vec<String> {
    let chars: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        let is_break = matches!(
            c,
            '\n' | '\r'
                | '\u{0b}'
                | '\u{0c}'
                | '\u{1c}'
                | '\u{1d}'
                | '\u{1e}'
                | '\u{85}'
                | '\u{2028}'
                | '\u{2029}'
        );
        if is_break {
            out.push(std::mem::take(&mut cur));
            if c == '\r' && chars.get(i + 1) == Some(&'\n') {
                i += 2;
            } else {
                i += 1;
            }
        } else {
            cur.push(c);
            i += 1;
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn py_repr_str(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::new();
    out.push(quote);
    for c in s.chars() {
        let o = c as u32;
        if c == '\\' {
            out.push_str("\\\\");
        } else if c == quote {
            out.push('\\');
            out.push(c);
        } else if c == '\n' {
            out.push_str("\\n");
        } else if c == '\r' {
            out.push_str("\\r");
        } else if c == '\t' {
            out.push_str("\\t");
        } else if o < 0x20 || o == 0x7f || (0x80..=0xa0).contains(&o) || o == 0xad {
            out.push_str(&format!("\\x{:02x}", o));
        } else {
            out.push(c);
        }
    }
    out.push(quote);
    out
}

fn py_repr_ser(v: &SerVal) -> String {
    match v {
        SerVal::Nil => "None".to_string(),
        SerVal::Bool(true) => "True".to_string(),
        SerVal::Bool(false) => "False".to_string(),
        SerVal::Int(i) => i.to_string(),
        SerVal::Float(f) => crate::common::py::py_repr_float(*f),
        SerVal::Str(s) => py_repr_str(s),
        SerVal::Opaque(t) => format!("('opaque', {})", py_repr_str(t)),
    }
}

// Coded by prostone
