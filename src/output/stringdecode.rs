// Made by prostone - leakd.fr

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::py::{char_len, char_slice, Int128, Num};
use crate::ir::var::Var;
use crate::syntax::ast::*;

const LIMIT: i64 = 2_000_000;
const MAX_STRING: usize = 1_048_576;

#[derive(Clone, Debug, Default)]
pub struct DecodeLog {
    pub pools: usize,
    pub pool_entries: usize,
    pub pool_reads: usize,
    pub ciphers: usize,
    pub cipher_calls: usize,
    pub cipher_strings: usize,
    pub source_line_groups: usize,
}

enum Flow {
    Unknown,
    Return(Value),
    Break,
    Continue,
}

type SResult<T> = Result<T, Flow>;

type TableRef = Rc<RefCell<TableData>>;

#[derive(Clone)]
enum Value {
    Nil,
    Bool(bool),
    Num(Num),
    Str(Rc<str>),
    Table(TableRef),
    Func(Rc<FnObj>),
    Native(Rc<str>),
    Lib(Rc<str>),
    Iter(Rc<IterObj>),
    Decoder(Rc<RefCell<Decoder>>),
    Getter(Rc<Getter>),
    Key(Rc<KeyObj>),
    Unknown,
    LostAlias,
}

struct FnObj {
    ast: Node,
    env: Env,
}

struct Getter {
    decoder: Rc<RefCell<Decoder>>,
}

struct IterObj {
    table: TableRef,
}

struct KeyObj {
    value: Num,
    decoder: Rc<RefCell<Decoder>>,
}

impl Value {
    fn is_num(&self) -> bool {
        matches!(self, Value::Num(_))
    }
    fn as_num(&self) -> Option<Num> {
        match self {
            Value::Num(n) => Some(*n),
            _ => None,
        }
    }
    fn is_nil(&self) -> bool {
        matches!(self, Value::Nil)
    }
    fn is_bool(&self) -> bool {
        matches!(self, Value::Bool(_))
    }
}

fn truth(v: &Value) -> bool {
    !matches!(v, Value::Nil | Value::Bool(false))
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum NumKey {
    Int(i128),
    Float(f64),
}

impl NumKey {
    fn from_num(n: Num) -> NumKey {
        match n {
            Num::Int(i) => NumKey::Int((i).to_i128()),
            Num::Float(f) => {
                if f.is_finite() && f.fract() == 0.0 && f.abs() <= 9007199254740992.0 {
                    NumKey::Int(f as i128)
                } else {
                    NumKey::Float(f)
                }
            }
        }
    }
    fn same(&self, other: &NumKey) -> bool {
        match (self, other) {
            (NumKey::Int(a), NumKey::Int(b)) => a == b,
            (NumKey::Float(a), NumKey::Float(b)) => a == b,
            (NumKey::Int(a), NumKey::Float(b)) | (NumKey::Float(b), NumKey::Int(a)) => {
                b.fract() == 0.0 && *a == *b as i128
            }
        }
    }
}

#[derive(Clone, PartialEq)]
enum TKey {
    Num(NumKey),
    Str(String),
}

fn value_key(v: &Value) -> Option<TKey> {
    match v {
        Value::Num(n) => Some(TKey::Num(NumKey::from_num(*n))),
        Value::Str(s) => Some(TKey::Str(s.to_string())),
        _ => None,
    }
}

struct TableData {
    items: Vec<(TKey, Value)>,
}

impl TableData {
    fn new() -> TableData {
        TableData { items: Vec::new() }
    }
    fn find(&self, key: &TKey) -> Option<usize> {
        self.items.iter().position(|(k, _)| k == key)
    }
    fn get(&self, key: &TKey) -> Option<Value> {
        self.find(key).map(|i| self.items[i].1.clone())
    }
    fn get_num(&self, n: Num) -> Option<Value> {
        self.get(&TKey::Num(NumKey::from_num(n)))
    }
    fn put(&mut self, key: TKey, value: Value) -> SResult<()> {
        if value.is_nil() {
            if let Some(i) = self.find(&key) {
                self.items.remove(i);
            }
        } else if let Some(i) = self.find(&key) {
            self.items[i].1 = value;
        } else {
            self.items.push((key, value));
        }
        if self.items.len() > 65536 {
            return Err(Flow::Unknown);
        }
        Ok(())
    }
    fn length(&self) -> i128 {
        let mut ints: HashSet<i128> = HashSet::new();
        for (k, _) in &self.items {
            if let TKey::Num(NumKey::Int(i)) = k {
                ints.insert(*i);
            }
        }
        let mut i: i128 = 0;
        while ints.contains(&(i + 1)) {
            i += 1;
        }
        i
    }
}

fn num_is_finite(n: &Num) -> bool {
    match n {
        Num::Int(_) => true,
        Num::Float(f) => f.is_finite(),
    }
}

fn num_abs_gt_2p53(n: &Num) -> bool {
    match n {
        Num::Int(i) => i.unsigned_abs() > (1u128 << 53),
        Num::Float(f) => f.abs() > 9007199254740992.0,
    }
}

fn num_eq(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x == y,
        (Num::Float(x), Num::Float(y)) => x == y,
        (Num::Int(x), Num::Float(y)) | (Num::Float(y), Num::Int(x)) => {
            y.fract() == 0.0 && x == y as i128
        }
    }
}

fn num_lt(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x < y,
        _ => a.as_f64() < b.as_f64(),
    }
}
fn num_le(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x <= y,
        _ => a.as_f64() <= b.as_f64(),
    }
}
fn num_gt(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x > y,
        _ => a.as_f64() > b.as_f64(),
    }
}
fn num_ge(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x >= y,
        _ => a.as_f64() >= b.as_f64(),
    }
}

fn num_add(a: Num, b: Num) -> SResult<Num> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x.checked_add(y).map(Num::Int).ok_or(Flow::Unknown),
        _ => Ok(Num::Float(a.as_f64() + b.as_f64())),
    }
}
fn num_sub(a: Num, b: Num) -> SResult<Num> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x.checked_sub(y).map(Num::Int).ok_or(Flow::Unknown),
        _ => Ok(Num::Float(a.as_f64() - b.as_f64())),
    }
}
fn num_mul(a: Num, b: Num) -> SResult<Num> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x.checked_mul(y).map(Num::Int).ok_or(Flow::Unknown),
        _ => Ok(Num::Float(a.as_f64() * b.as_f64())),
    }
}
fn num_div(a: Num, b: Num) -> SResult<Num> {
    if b.is_zero() {
        return Err(Flow::Unknown);
    } else {
        Ok(Num::Float(a.as_f64() / b.as_f64()))
    }
}
fn num_mod(a: Num, b: Num) -> SResult<Num> {
    if b.is_zero() {
        return Err(Flow::Unknown);
    }
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => {
            let r = x % y;
            let v = if r != 0 && (r < 0) != (y < 0) {
                r + y
            } else {
                r
            };
            Ok(Num::Int(v))
        }
        _ => {
            let af = a.as_f64();
            let bf = b.as_f64();
            let q = (af / bf).floor();
            Ok(Num::Float(af - q * bf))
        }
    }
}
fn num_pow(a: Num, b: Num) -> SResult<Num> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => {
            if y >= 0 {
                if y > u32::MAX as i128 {
                    return Err(Flow::Unknown);
                }
                x.checked_pow((y).to_i128() as u32)
                    .map(Num::Int)
                    .ok_or(Flow::Unknown)
            } else {
                if x == 0 {
                    return Err(Flow::Unknown);
                }
                Ok(Num::Float(
                    ((x).to_i128() as f64).powf((y).to_i128() as f64),
                ))
            }
        }
        _ => Ok(Num::Float(a.as_f64().powf(b.as_f64()))),
    }
}

fn num_trunc_i128(n: Num) -> Option<i128> {
    match n {
        Num::Int(i) => Some((i).to_i128()),
        Num::Float(f) => {
            if f.is_finite() {
                Some(f.trunc() as i128)
            } else {
                None
            }
        }
    }
}

fn py_int_value(v: &Value) -> Option<i128> {
    match v {
        Value::Num(n) => num_trunc_i128(*n),
        Value::Bool(b) => Some(if *b { 1 } else { 0 }),
        Value::Str(s) => py_int_str(s),
        _ => None,
    }
}

fn py_int_str(s: &str) -> Option<i128> {
    let t = s.trim();
    let t = t.replace('_', "");
    if t.is_empty() {
        return None;
    }
    let (neg, body) = match t.chars().next() {
        Some('+') => (false, &t[1..]),
        Some('-') => (true, &t[1..]),
        _ => (false, &t[..]),
    };
    if body.is_empty() || !body.chars().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let val: i128 = body.parse().ok()?;
    Some(if neg { -val } else { val })
}

fn num_is_integral(n: Num) -> bool {
    match n {
        Num::Int(_) => true,
        Num::Float(f) => f.is_finite() && f == f.trunc(),
    }
}

fn static_equal(a: &Value, b: &Value) -> bool {
    if a.is_bool() != b.is_bool() {
        return false;
    }
    plain_equal(a, b)
}

fn plain_equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Nil, Value::Nil) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Num(x), Value::Num(y)) => num_eq(*x, *y),
        (Value::Bool(x), Value::Num(y)) | (Value::Num(y), Value::Bool(x)) => {
            if *x {
                num_eq(*y, Num::Int(Int128::from_i128(1)))
            } else {
                num_eq(*y, Num::Int(Int128::from_i128(0)))
            }
        }
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Table(x), Value::Table(y)) => Rc::ptr_eq(x, y),
        (Value::Iter(x), Value::Iter(y)) => Rc::ptr_eq(x, y),
        (Value::Func(x), Value::Func(y)) => Rc::ptr_eq(x, y),
        (Value::Native(x), Value::Native(y)) => Rc::ptr_eq(x, y),
        (Value::Lib(x), Value::Lib(y)) => Rc::ptr_eq(x, y),
        (Value::Decoder(x), Value::Decoder(y)) => Rc::ptr_eq(x, y),
        (Value::Getter(x), Value::Getter(y)) => Rc::ptr_eq(x, y),
        (Value::Key(x), Value::Key(y)) => Rc::ptr_eq(x, y),
        (Value::Unknown, Value::Unknown) => true,
        (Value::LostAlias, Value::LostAlias) => true,
        _ => false,
    }
}

fn value_type_tag(v: &Value) -> u8 {
    match v {
        Value::Nil => 0,
        Value::Bool(_) => 1,
        Value::Num(Num::Int(_)) => 2,
        Value::Num(Num::Float(_)) => 3,
        Value::Str(_) => 4,
        Value::Table(_) => 5,
        Value::Func(_) => 6,
        Value::Native(_) => 7,
        Value::Lib(_) => 8,
        Value::Iter(_) => 9,
        Value::Decoder(_) => 10,
        Value::Getter(_) => 11,
        Value::Key(_) => 12,
        Value::Unknown => 13,
        Value::LostAlias => 14,
    }
}

// prostone @ leakd.fr

fn value_identity(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Nil, Value::Nil) => true,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => Rc::ptr_eq(x, y),
        (Value::Table(x), Value::Table(y)) => Rc::ptr_eq(x, y),
        (Value::Iter(x), Value::Iter(y)) => Rc::ptr_eq(x, y),
        (Value::Func(x), Value::Func(y)) => Rc::ptr_eq(x, y),
        (Value::Native(x), Value::Native(y)) => Rc::ptr_eq(x, y),
        (Value::Lib(x), Value::Lib(y)) => Rc::ptr_eq(x, y),
        (Value::Decoder(x), Value::Decoder(y)) => Rc::ptr_eq(x, y),
        (Value::Getter(x), Value::Getter(y)) => Rc::ptr_eq(x, y),
        (Value::Key(x), Value::Key(y)) => Rc::ptr_eq(x, y),
        (Value::Unknown, Value::Unknown) => true,
        (Value::LostAlias, Value::LostAlias) => true,
        _ => false,
    }
}

fn same_value(a: &Value, b: &Value) -> bool {
    if value_identity(a, b) {
        return true;
    }
    if let (Value::Key(x), Value::Key(y)) = (a, b) {
        return Rc::ptr_eq(&x.decoder, &y.decoder) && num_eq(x.value, y.value);
    }
    if value_type_tag(a) != value_type_tag(b) {
        return false;
    }
    match (a, b) {
        (Value::Num(x), Value::Num(y)) => num_eq(*x, *y),
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Nil, Value::Nil) => true,
        _ => false,
    }
}

fn py_str(v: &Value) -> String {
    match v {
        Value::Str(s) => s.to_string(),
        Value::Num(Num::Int(i)) => i.to_string(),
        Value::Num(Num::Float(f)) => crate::common::py::py_repr_float(*f),
        Value::Bool(b) => (if *b { "True" } else { "False" }).to_string(),
        Value::Nil => "None".to_string(),
        Value::Native(n) => n.to_string(),
        Value::Lib(n) => n.to_string(),
        _ => "<object>".to_string(),
    }
}

fn is_builtin(name: &str) -> bool {
    matches!(
        name,
        "type"
            | "tonumber"
            | "ipairs"
            | "setmetatable"
            | "math.floor"
            | "string.len"
            | "string.sub"
            | "string.char"
            | "string.byte"
            | "table.insert"
            | "table.remove"
            | "table.concat"
    )
}

struct EnvData {
    values: Vec<(Var, Value)>,
    parent: Option<Env>,
}

type Env = Rc<RefCell<EnvData>>;

fn env_new() -> Env {
    Rc::new(RefCell::new(EnvData {
        values: Vec::new(),
        parent: None,
    }))
}

fn env_child(parent: &Env) -> Env {
    Rc::new(RefCell::new(EnvData {
        values: Vec::new(),
        parent: Some(parent.clone()),
    }))
}

fn vk(v: &Var) -> usize {
    Rc::as_ptr(v) as usize
}

fn vk_opt(v: &Option<Var>) -> Option<usize> {
    v.as_ref().map(vk)
}

fn env_has_local(env: &Env, v: &Var) -> bool {
    env.borrow().values.iter().any(|(k, _)| Rc::ptr_eq(k, v))
}

fn env_get(env: &Env, v: &Var) -> SResult<Value> {
    let mut cur = Some(env.clone());
    while let Some(e) = cur {
        let (found, parent) = {
            let d = e.borrow();
            let found = d
                .values
                .iter()
                .find(|(k, _)| Rc::ptr_eq(k, v))
                .map(|(_, val)| val.clone());
            (found, d.parent.clone())
        };
        if let Some(val) = found {
            return Ok(val);
        }
        cur = parent;
    }
    Err(Flow::Unknown)
}

fn env_set_local(env: &Env, v: &Var, val: Value) {
    let mut d = env.borrow_mut();
    if let Some(slot) = d.values.iter_mut().find(|(k, _)| Rc::ptr_eq(k, v)) {
        slot.1 = val;
    } else {
        d.values.push((v.clone(), val));
    }
}

fn env_set(env: &Env, v: &Var, val: Value) -> SResult<()> {
    let mut cur = Some(env.clone());
    while let Some(e) = cur {
        let mut d = e.borrow_mut();
        if let Some(slot) = d.values.iter_mut().find(|(k, _)| Rc::ptr_eq(k, v)) {
            slot.1 = val;
            return Ok(());
        }
        let parent = d.parent.clone();
        drop(d);
        cur = parent;
    }
    Err(Flow::Unknown)
}

fn unparen(e: &Node) -> Node {
    let mut cur = e.clone();
    loop {
        let next = match &*cur.k() {
            Kind::Paren { expr } => Some(expr.clone()),
            _ => None,
        };
        match next {
            Some(n) => cur = n,
            None => return cur,
        }
    }
}

fn var_of(e: &Node) -> Option<Var> {
    let e = unparen(e);
    let out = match &*e.k() {
        Kind::Name { var, .. } => var.clone(),
        _ => None,
    };
    out
}

fn var_eq(a: &Var, b: &Var) -> bool {
    Rc::ptr_eq(a, b)
}

fn single_local(s: &Node) -> Option<(Var, Node)> {
    if let Kind::Local(l) = &*s.k() {
        let vars = l.vars.as_ref()?;
        if vars.len() == 1 && l.exprs.len() == 1 {
            return Some((vars[0].clone(), l.exprs[0].clone()));
        }
    }
    None
}

fn empty_table(e: &Node) -> bool {
    matches!(&*e.k(), Kind::Table(f) if f.is_empty())
}

fn literal_val(e: &Node) -> Option<Value> {
    let e = unparen(e);
    let out = match &*e.k() {
        Kind::Str(s) => Some(Value::Str(s.clone())),
        Kind::Number(n) => Some(Value::Num(n.to_num())),
        Kind::TrueE => Some(Value::Bool(true)),
        Kind::FalseE => Some(Value::Bool(false)),
        Kind::Nil => Some(Value::Nil),
        _ => None,
    };
    out
}

fn literal_is_one(e: &Node) -> bool {
    match literal_val(e) {
        Some(Value::Num(n)) => num_eq(n, Num::Int(Int128::from_i128(1))),
        Some(Value::Bool(b)) => b,
        _ => false,
    }
}

fn literal_is_zero(e: &Node) -> bool {
    match literal_val(e) {
        Some(Value::Num(n)) => num_eq(n, Num::Int(Int128::from_i128(0))),
        Some(Value::Bool(b)) => !b,
        _ => false,
    }
}

fn literal_is_str(e: &Node, s: &str) -> bool {
    match literal_val(e) {
        Some(Value::Str(v)) => &*v == s,
        _ => false,
    }
}

fn literal_in_protected(e: &Node, protected: &[&str]) -> bool {
    match literal_val(e) {
        Some(Value::Str(v)) => protected.iter().any(|p| &*v == *p),
        _ => false,
    }
}

fn global_member(e: &Node, library: &str, member: &str) -> bool {
    let e = unparen(e);
    if let Kind::Index { obj, key } = &*e.k() {
        if let Kind::Name { name, var } = &*unparen(obj).k() {
            return var.is_none() && &**name == library && literal_is_str(key, member);
        }
    }
    false
}

fn clone_fields(fields: &[Field]) -> Vec<(FieldKind, Option<Node>, Node)> {
    fields
        .iter()
        .map(|Field(k, key, v)| (*k, key.clone(), v.clone()))
        .collect()
}

fn func_parts(f: &Node) -> Option<(bool, Option<Vec<Var>>, Vec<Node>)> {
    match &*f.k() {
        Kind::Function(d) => Some((d.is_vararg, d.pvars.clone(), d.body.clone())),
        _ => None,
    }
}

fn local_statement_vars(s: &Node) -> Vec<Var> {
    match &*s.k() {
        Kind::Local(l) => l.vars.clone().unwrap_or_default(),
        Kind::NumFor(s) => s.vars.clone().unwrap_or_default(),
        Kind::GenFor(s) => s.vars.clone().unwrap_or_default(),
        Kind::LocalFunction(s) => s.vars.clone().unwrap_or_default(),
        _ => Vec::new(),
    }
}

fn has_single_char_string(st: &Node) -> bool {
    walk_block(std::slice::from_ref(st))
        .iter()
        .any(|n| match &*n.k() {
            Kind::Str(s) => char_len(s) == 1,
            _ => false,
        })
}

struct Static {
    remaining: i64,
    depth: usize,
}

impl Static {
    fn new() -> Static {
        Static {
            remaining: LIMIT,
            depth: 0,
        }
    }
    fn tick(&mut self) -> SResult<()> {
        self.remaining -= 1;
        if self.remaining < 0 {
            return Err(Flow::Unknown);
        }
        Ok(())
    }

    fn expr(&mut self, e: &Node, env: &Env) -> SResult<Value> {
        self.tick()?;
        let e = unparen(e);
        let out = match &*e.k() {
            Kind::Str(s) => Ok(Value::Str(s.clone())),
            Kind::Number(n) => {
                if !num_is_finite(&n.to_num()) || num_abs_gt_2p53(&n.to_num()) {
                    return Err(Flow::Unknown);
                }
                Ok(Value::Num(n.to_num()))
            }
            Kind::Nil => Ok(Value::Nil),
            Kind::TrueE => Ok(Value::Bool(true)),
            Kind::FalseE => Ok(Value::Bool(false)),
            Kind::Name { name, var } => {
                if let Some(v) = var {
                    return env_get(env, v);
                }
                if is_builtin(name) {
                    return Ok(Value::Native(Rc::from(&**name)));
                }
                if &**name == "math" || &**name == "string" || &**name == "table" {
                    return Ok(Value::Lib(Rc::from(&**name)));
                }
                Err(Flow::Unknown)
            }
            Kind::Table(fields) => {
                let fields = clone_fields(fields);
                let out = Rc::new(RefCell::new(TableData::new()));
                let mut i: i128 = 1;
                for (kind, key, val) in fields {
                    let k = if kind == FieldKind::Pos {
                        let k = Value::Num(Num::Int(Int128::from_i128(i)));
                        i += 1;
                        k
                    } else {
                        let key = key.ok_or(Flow::Unknown)?;
                        self.expr(&key, env)?
                    };
                    let v = self.expr(&val, env)?;
                    let tk = value_key(&k).ok_or(Flow::Unknown)?;
                    out.borrow_mut().put(tk, v)?;
                }
                Ok(Value::Table(out))
            }
            Kind::Index { obj, key } => {
                let obj = self.expr(obj, env)?;
                let key = self.expr(key, env)?;
                if let Value::Table(t) = &obj {
                    let tk = value_key(&key).ok_or(Flow::Unknown)?;
                    let got = t.borrow().get(&tk).unwrap_or(Value::Nil);
                    return Ok(got);
                }
                if let Value::Lib(name) = &obj {
                    let full = format!("{}.{}", name, py_str(&key));
                    if is_builtin(&full) {
                        return Ok(Value::Native(Rc::from(full.as_str())));
                    }
                }
                Err(Flow::Unknown)
            }
            Kind::Function(_) => Ok(Value::Func(Rc::new(FnObj {
                ast: e.clone(),
                env: env.clone(),
            }))),
            Kind::UnOp { op, operand } => {
                let a = self.expr(operand, env)?;
                if *op == "not" {
                    return Ok(Value::Bool(!truth(&a)));
                }
                if *op == "#" {
                    if let Value::Str(s) = &a {
                        return Ok(Value::Num(Num::Int(Int128::from_i128(char_len(s) as i128))));
                    }
                    if let Value::Table(t) = &a {
                        return Ok(Value::Num(Num::Int(Int128::from_i128(t.borrow().length()))));
                    }
                }
                if *op == "-" {
                    if let Value::Num(n) = &a {
                        return Ok(Value::Num(n.negate()));
                    }
                }
                Err(Flow::Unknown)
            }
            Kind::BinOp { op, left, right } => {
                let a = self.expr(left, env)?;
                if *op == "and" {
                    return if truth(&a) {
                        self.expr(right, env)
                    } else {
                        Ok(a)
                    };
                }
                if *op == "or" {
                    return if truth(&a) {
                        Ok(a)
                    } else {
                        self.expr(right, env)
                    };
                }
                let b = self.expr(right, env)?;
                if *op == "==" {
                    return Ok(Value::Bool(static_equal(&a, &b)));
                }
                if *op == "~=" {
                    return Ok(Value::Bool(!static_equal(&a, &b)));
                }
                if *op == ".." {
                    if let (Value::Str(x), Value::Str(y)) = (&a, &b) {
                        if char_len(x) + char_len(y) > MAX_STRING {
                            return Err(Flow::Unknown);
                        }
                        let mut out = x.to_string();
                        out.push_str(y);
                        return Ok(Value::Str(Rc::from(out.as_str())));
                    }
                }
                let (na, nb) = match (&a, &b) {
                    (Value::Num(x), Value::Num(y)) => (*x, *y),
                    _ => return Err(Flow::Unknown),
                };
                if *op == "<" {
                    return Ok(Value::Bool(num_lt(na, nb)));
                }
                if *op == "<=" {
                    return Ok(Value::Bool(num_le(na, nb)));
                }
                if *op == ">" {
                    return Ok(Value::Bool(num_gt(na, nb)));
                }
                if *op == ">=" {
                    return Ok(Value::Bool(num_ge(na, nb)));
                }
                let x = if *op == "+" {
                    num_add(na, nb)?
                } else if *op == "-" {
                    num_sub(na, nb)?
                } else if *op == "*" {
                    num_mul(na, nb)?
                } else if *op == "/" {
                    num_div(na, nb)?
                } else if *op == "%" {
                    num_mod(na, nb)?
                } else if *op == "^" {
                    match nb {
                        Num::Int(i) => {
                            if i.unsigned_abs() > 64 {
                                return Err(Flow::Unknown);
                            }
                        }
                        Num::Float(f) => {
                            if f.abs() > 64.0 {
                                return Err(Flow::Unknown);
                            }
                        }
                    }
                    num_pow(na, nb)?
                } else {
                    return Err(Flow::Unknown);
                };
                if !num_is_finite(&x) || num_abs_gt_2p53(&x) {
                    return Err(Flow::Unknown);
                }
                Ok(Value::Num(x))
            }
            Kind::Call { func, args } => {
                let f = self.expr(func, env)?;
                let mut vals = Vec::with_capacity(args.len());
                for a in args.iter() {
                    vals.push(self.expr(a, env)?);
                }
                self.call(&f, vals)
            }
            _ => Err(Flow::Unknown),
        };
        out
    }

    fn call(&mut self, f: &Value, args: Vec<Value>) -> SResult<Value> {
        self.tick()?;
        match f {
            Value::Func(func) => {
                let (is_vararg, pvars, body) = func_parts(&func.ast).ok_or(Flow::Unknown)?;
                let pvars = pvars.ok_or(Flow::Unknown)?;
                if is_vararg || args.len() != pvars.len() || self.depth >= 8 {
                    return Err(Flow::Unknown);
                }
                let frame = env_child(&func.env);
                for (v, a) in pvars.iter().zip(args.into_iter()) {
                    env_set_local(&frame, v, a);
                }
                self.depth += 1;
                let res = self.block(&body, &frame);
                self.depth -= 1;
                match res {
                    Ok(()) => Err(Flow::Unknown),
                    Err(Flow::Return(v)) => Ok(v),
                    Err(e) => Err(e),
                }
            }
            Value::Native(name) => native_call(name.clone(), args),
            _ => Err(Flow::Unknown),
        }
    }

    fn block(&mut self, body: &[Node], env: &Env) -> SResult<()> {
        for s in body {
            self.stat(s, env)?;
        }
        Ok(())
    }

    fn stat(&mut self, s: &Node, env: &Env) -> SResult<()> {
        self.tick()?;
        match &*s.k() {
            Kind::Local(l) => {
                let vars = l.vars.clone().unwrap_or_default();
                if l.exprs.len() > vars.len() {
                    return Err(Flow::Unknown);
                }
                let mut vals = Vec::with_capacity(l.exprs.len());
                for e in &l.exprs {
                    vals.push(self.expr(e, env)?);
                }
                for (i, v) in vars.iter().enumerate() {
                    let val = vals.get(i).cloned().unwrap_or(Value::Nil);
                    env_set_local(env, v, val);
                }
                Ok(())
            }
            Kind::LocalFunction(l) => {
                let vars = l.vars.clone().unwrap_or_default();
                if vars.len() != 1 {
                    return Err(Flow::Unknown);
                }
                let f = Value::Func(Rc::new(FnObj {
                    ast: l.func.clone(),
                    env: env.clone(),
                }));
                env_set_local(env, &vars[0], f);
                Ok(())
            }
            Kind::Assign { targets, exprs } => {
                if targets.len() != exprs.len() {
                    return Err(Flow::Unknown);
                }
                enum Loc {
                    Var(Var),
                    Tbl(TableRef, TKey),
                }
                let mut locations = Vec::with_capacity(targets.len());
                for target in targets.iter() {
                    match &*target.k() {
                        Kind::Name { var: Some(v), .. } => locations.push(Loc::Var(v.clone())),
                        Kind::Index { obj, key } => {
                            let objv = self.expr(obj, env)?;
                            let keyv = self.expr(key, env)?;
                            let t = match objv {
                                Value::Table(t) => t,
                                _ => return Err(Flow::Unknown),
                            };
                            let tk = value_key(&keyv).ok_or(Flow::Unknown)?;
                            locations.push(Loc::Tbl(t, tk));
                        }
                        _ => return Err(Flow::Unknown),
                    }
                }
                let mut vals = Vec::with_capacity(exprs.len());
                for e in exprs.iter() {
                    vals.push(self.expr(e, env)?);
                }
                for (loc, val) in locations.into_iter().zip(vals.into_iter()) {
                    match loc {
                        Loc::Var(v) => {
                            env_set(env, &v, val)?;
                        }
                        Loc::Tbl(t, tk) => {
                            t.borrow_mut().put(tk, val)?;
                        }
                    }
                }
                Ok(())
            }
            Kind::CallStat { call } => {
                self.expr(call, env)?;
                Ok(())
            }
            Kind::If(st) => {
                for (test, body) in st.tests.iter().zip(st.blocks.iter()) {
                    if truth(&self.expr(test, env)?) {
                        return self.block(body, &env_child(env));
                    }
                }
                if let Some(orelse) = &st.orelse {
                    return self.block(orelse, &env_child(env));
                }
                Ok(())
            }
            Kind::NumFor(st) => {
                let a = self.expr(&st.start, env)?;
                let b = self.expr(&st.stop, env)?;
                let step = match &st.step {
                    Some(x) => self.expr(x, env)?,
                    None => Value::Num(Num::Int(Int128::from_i128(1))),
                };
                let (na, nb, ns) = match (&a, &b, &step) {
                    (Value::Num(x), Value::Num(y), Value::Num(z)) => (*x, *y, *z),
                    _ => return Err(Flow::Unknown),
                };
                if !num_is_finite(&na) || !num_is_finite(&nb) || !num_is_finite(&ns) || ns.is_zero()
                {
                    return Err(Flow::Unknown);
                }
                let span = ((nb.as_f64() - na.as_f64()) / ns.as_f64()).abs();
                if span > 65536.0 {
                    return Err(Flow::Unknown);
                }
                let vars = st.vars.clone().unwrap_or_default();
                if vars.is_empty() {
                    return Err(Flow::Unknown);
                }
                let mut i = na;
                loop {
                    let cont = if !num_lt(ns, Num::Int(Int128::from_i128(0))) {
                        num_le(i, nb)
                    } else {
                        num_ge(i, nb)
                    };
                    if !cont {
                        break;
                    }
                    let frame = env_child(env);
                    env_set_local(&frame, &vars[0], Value::Num(i));
                    match self.block(&st.body, &frame) {
                        Ok(()) => {}
                        Err(Flow::Break) => break,
                        Err(Flow::Continue) => {}
                        Err(e) => return Err(e),
                    }
                    i = num_add(i, ns)?;
                }
                Ok(())
            }
            Kind::GenFor(st) => {
                if st.exprs.len() != 1 {
                    return Err(Flow::Unknown);
                }
                let it = self.expr(&st.exprs[0], env)?;
                let table = match it {
                    Value::Iter(t) => t.table.clone(),
                    _ => return Err(Flow::Unknown),
                };
                let vars = st.vars.clone().unwrap_or_default();
                if vars.len() != 2 {
                    return Err(Flow::Unknown);
                }
                let mut i: i128 = 1;
                loop {
                    let val = table.borrow().get_num(Num::Int(Int128::from_i128(i)));
                    let val = match val {
                        Some(v) => v,
                        None => break,
                    };
                    let frame = env_child(env);
                    env_set_local(&frame, &vars[0], Value::Num(Num::Int(Int128::from_i128(i))));
                    env_set_local(&frame, &vars[1], val);
                    match self.block(&st.body, &frame) {
                        Ok(()) => {}
                        Err(Flow::Break) => break,
                        Err(Flow::Continue) => {}
                        Err(e) => return Err(e),
                    }
                    i += 1;
                }
                Ok(())
            }
            Kind::Repeat { body, cond } => {
                loop {
                    let frame = env_child(env);
                    match self.block(body, &frame) {
                        Ok(()) => {}
                        Err(Flow::Break) => break,
                        Err(Flow::Continue) => {}
                        Err(e) => return Err(e),
                    }
                    if truth(&self.expr(cond, &frame)?) {
                        break;
                    }
                }
                Ok(())
            }
            Kind::While { cond, body } => {
                loop {
                    if !truth(&self.expr(cond, env)?) {
                        break;
                    }
                    let frame = env_child(env);
                    match self.block(body, &frame) {
                        Ok(()) => {}
                        Err(Flow::Break) => break,
                        Err(Flow::Continue) => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            }
            Kind::Do { body } => self.block(body, &env_child(env)),
            Kind::Return { exprs } => {
                if exprs.len() != 1 {
                    return Err(Flow::Unknown);
                }
                let v = self.expr(&exprs[0], env)?;
                Err(Flow::Return(v))
            }
            Kind::Break => Err(Flow::Break),
            Kind::Continue => Err(Flow::Continue),
            _ => Err(Flow::Unknown),
        }
    }
}

// By LeakD - leakd.fr

fn native_call(name: Rc<str>, args: Vec<Value>) -> SResult<Value> {
    let name_s: &str = &name;
    if name_s == "type" && args.len() == 1 {
        let x = &args[0];
        let t = match x {
            Value::Nil => Some("nil"),
            Value::Bool(_) => Some("boolean"),
            Value::Str(_) => Some("string"),
            Value::Num(_) => Some("number"),
            Value::Table(_) => Some("table"),
            Value::Func(_) | Value::Native(_) => Some("function"),
            _ => None,
        };
        if let Some(t) = t {
            return Ok(Value::Str(Rc::from(t)));
        }
    }
    if name_s == "tonumber" && args.len() == 1 && args[0].is_num() {
        return Ok(args[0].clone());
    }
    if name_s == "ipairs" && args.len() == 1 {
        if let Value::Table(t) = &args[0] {
            return Ok(Value::Iter(Rc::new(IterObj { table: t.clone() })));
        }
    }
    if name_s == "math.floor" && args.len() == 1 {
        if let Value::Num(n) = &args[0] {
            return Ok(Value::Num(Num::Int(Int128::from_i128(
                n.as_f64().floor() as i128
            ))));
        }
    }
    if name_s == "string.len" && args.len() == 1 {
        if let Value::Str(s) = &args[0] {
            return Ok(Value::Num(Num::Int(Int128::from_i128(char_len(s) as i128))));
        }
    }
    if name_s == "string.sub" && (2..=3).contains(&args.len()) {
        if let Value::Str(s) = &args[0] {
            let start = args[1].as_num().ok_or(Flow::Unknown)?;
            let stop = if args.len() == 3 {
                args[2].as_num().ok_or(Flow::Unknown)?
            } else {
                Num::Int(Int128::from_i128(char_len(s) as i128))
            };
            let mut start = num_trunc_i128(start).ok_or(Flow::Unknown)?;
            let mut stop = num_trunc_i128(stop).ok_or(Flow::Unknown)?;
            let len = char_len(s) as i128;
            if start < 0 {
                start = len + start + 1;
            }
            if stop < 0 {
                stop = len + stop + 1;
            }
            let lo = (start.max(1) - 1).max(0) as usize;
            let hi = (0i128.max(stop.min(len))).max(0) as usize;
            return Ok(Value::Str(Rc::from(char_slice(s, lo, hi).as_str())));
        }
    }
    if name_s == "string.char" {
        let mut ok = true;
        let mut out = String::new();
        for a in &args {
            match a {
                Value::Num(n) => {
                    if !num_is_integral(*n) {
                        ok = false;
                        break;
                    }
                    let v = n.as_f64();
                    if !(0.0..=255.0).contains(&v) {
                        ok = false;
                        break;
                    }
                    out.push(v as u8 as char);
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            return Ok(Value::Str(Rc::from(out.as_str())));
        }
    }
    if name_s == "string.byte" && (1..=2).contains(&args.len()) {
        if let Value::Str(s) = &args[0] {
            let mut i = if args.len() == 2 {
                py_int_value(&args[1]).ok_or(Flow::Unknown)?
            } else {
                1
            };
            let len = char_len(s) as i128;
            if i < 0 {
                i = len + i + 1;
            }
            if 1 <= i && i <= len {
                let b = crate::common::py::char_byte(s, (i - 1) as usize).ok_or(Flow::Unknown)?;
                return Ok(Value::Num(Num::Int(Int128::from_i128(b as i128))));
            }
            return Err(Flow::Unknown);
        }
    }
    if name_s == "table.concat" && args.len() == 1 {
        if let Value::Table(t) = &args[0] {
            let tb = t.borrow();
            let n = tb.length();
            let mut vals = Vec::new();
            let mut total: usize = 0;
            for i in 1..=n {
                match tb.get_num(Num::Int(Int128::from_i128(i))) {
                    Some(Value::Str(s)) => {
                        total += char_len(&s);
                        vals.push(s);
                    }
                    _ => return Err(Flow::Unknown),
                }
            }
            if total > MAX_STRING {
                return Err(Flow::Unknown);
            }
            let mut out = String::new();
            for v in vals {
                out.push_str(&v);
            }
            return Ok(Value::Str(Rc::from(out.as_str())));
        }
    }
    if name_s == "table.insert" && args.len() == 2 {
        if let Value::Table(t) = &args[0] {
            let n = t.borrow().length();
            let key = TKey::Num(NumKey::from_num(Num::Int(Int128::from_i128(n + 1))));
            t.borrow_mut().put(key, args[1].clone())?;
            return Ok(Value::Nil);
        }
    }
    if name_s == "table.remove" && (1..=2).contains(&args.len()) {
        if let Value::Table(t) = &args[0] {
            let n = t.borrow().length();
            let i = if args.len() == 2 {
                py_int_value(&args[1]).ok_or(Flow::Unknown)?
            } else {
                n
            };
            if n == 0 || !(1 <= i && i <= n) {
                return Err(Flow::Unknown);
            }
            let val = t
                .borrow()
                .get_num(Num::Int(Int128::from_i128(i)))
                .unwrap_or(Value::Nil);
            let mut j = i;
            while j < n {
                let nxt = t
                    .borrow()
                    .get_num(Num::Int(Int128::from_i128(j + 1)))
                    .unwrap_or(Value::Nil);
                t.borrow_mut().put(
                    TKey::Num(NumKey::from_num(Num::Int(Int128::from_i128(j)))),
                    nxt,
                )?;
                j += 1;
            }
            t.borrow_mut().put(
                TKey::Num(NumKey::from_num(Num::Int(Int128::from_i128(n)))),
                Value::Nil,
            )?;
            return Ok(val);
        }
    }
    Err(Flow::Unknown)
}

struct Decoder {
    var: Var,
    func: Value,
    static_: Static,
    cache: TableRef,
    private: HashSet<Option<usize>>,
    scaffolding: Vec<Node>,
    getter: Var,
    values: Vec<(NumKey, Rc<str>)>,
    raw: Vec<(NumKey, Rc<str>)>,
}

impl Decoder {
    fn value_for(&self, key: Num) -> Option<Rc<str>> {
        let nk = NumKey::from_num(key);
        self.values
            .iter()
            .find(|(k, _)| k.same(&nk))
            .map(|(_, v)| v.clone())
    }

    fn has_value(&self, key: Num) -> bool {
        let nk = NumKey::from_num(key);
        self.values.iter().any(|(k, _)| k.same(&nk))
    }

    fn decode(&mut self, raw: &Value, key: &Value) -> SResult<Num> {
        let raw_s = match raw {
            Value::Str(s) => s.clone(),
            _ => return Err(Flow::Unknown),
        };
        let key_n = match key {
            Value::Num(n) => *n,
            _ => return Err(Flow::Unknown),
        };
        if !num_is_integral(key_n) {
            return Err(Flow::Unknown);
        }
        if num_lt(key_n, Num::Int(Int128::from_i128(0)))
            || num_gt(key_n, Num::Int(Int128::from_i128(1 << 53)))
        {
            return Err(Flow::Unknown);
        }
        let nk = NumKey::from_num(key_n);
        if let Some((_, prev)) = self.raw.iter().find(|(k, _)| k.same(&nk)) {
            if prev.as_ref() != raw_s.as_ref() {
                return Err(Flow::Unknown);
            }
        }
        if let Some(slot) = self.raw.iter_mut().find(|(k, _)| k.same(&nk)) {
            slot.1 = raw_s.clone();
        } else {
            self.raw.push((nk, raw_s.clone()));
        }
        if self.has_value(key_n) {
            return Ok(key_n);
        }
        self.static_.remaining = LIMIT;
        let result = self
            .static_
            .call(&self.func, vec![raw.clone(), key.clone()])?;
        let value = self.cache.borrow().get_num(key_n).unwrap_or(Value::Nil);
        let value_s = match &value {
            Value::Str(s) => s.clone(),
            _ => return Err(Flow::Unknown),
        };
        if !plain_equal(&result, key) || char_len(&value_s) != char_len(&raw_s) {
            return Err(Flow::Unknown);
        }
        if let Some(slot) = self.values.iter_mut().find(|(k, _)| k.same(&nk)) {
            slot.1 = value_s;
        } else {
            self.values.push((nk, value_s));
        }
        Ok(key_n)
    }
}

#[derive(Clone)]
struct Pool {
    var: Var,
    accessor: Var,
    value: Env,
    nodes: Vec<Node>,
}

fn find_pool(body: &[Node], start: usize) -> SResult<Option<Pool>> {
    let s = match body.get(start) {
        Some(s) => s,
        None => return Ok(None),
    };
    let (svar, sexpr) = match single_local(s) {
        Some(x) => x,
        None => return Ok(None),
    };
    let fields = match &*sexpr.k() {
        Kind::Table(f) => clone_fields(f),
        _ => return Ok(None),
    };
    if fields.len() < 2
        || fields
            .iter()
            .any(|(k, _, v)| *k != FieldKind::Pos || !matches!(&*v.k(), Kind::Str(_)))
    {
        return Ok(None);
    }
    if start + 2 >= body.len() {
        return Ok(None);
    }
    let acc = &body[start + 1];
    let (accvars, accfunc) = match &*acc.k() {
        Kind::LocalFunction(l) => match l.vars.clone() {
            Some(v) => (v, l.func.clone()),
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    if accvars.len() != 1 {
        return Ok(None);
    }
    let (_, pvars, fbody) = match func_parts(&accfunc) {
        Some(x) => x,
        None => return Ok(None),
    };
    let pvars = match pvars {
        Some(v) => v,
        None => return Ok(None),
    };
    if pvars.len() != 1 || fbody.len() != 1 {
        return Ok(None);
    }
    let ret = match &*fbody[0].k() {
        Kind::Return { exprs } if exprs.len() == 1 => exprs[0].clone(),
        _ => return Ok(None),
    };
    let (ret_obj, ret_key) = match &*ret.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return Ok(None),
    };
    let rv = match var_of(&ret_obj) {
        Some(v) => v,
        None => return Ok(None),
    };
    if !var_eq(&rv, &svar) {
        return Ok(None);
    }
    let key = unparen(&ret_key);
    let (bleft, bright) = match &*key.k() {
        Kind::BinOp { op, left, right } if *op == "+" => (left.clone(), right.clone()),
        _ => return Ok(None),
    };
    let lv = match var_of(&bleft) {
        Some(v) => v,
        None => return Ok(None),
    };
    if !var_eq(&lv, &pvars[0]) {
        return Ok(None);
    }
    if !matches!(&*bright.k(), Kind::Number(_)) {
        return Ok(None);
    }
    let mut static_ = Static::new();
    let env = env_new();
    static_.stat(s, &env)?;
    static_.stat(acc, &env)?;
    let mut nodes = vec![s.clone(), acc.clone()];
    let mut mutated = false;
    let end = (start + 66).min(body.len());
    for st in &body[start + 2..end] {
        if !matches!(&*st.k(), Kind::Local(_) | Kind::GenFor(_) | Kind::NumFor(_)) {
            break;
        }
        if static_.stat(st, &env).is_err() {
            return Ok(None);
        }
        nodes.push(st.clone());
        if matches!(&*st.k(), Kind::GenFor(_) | Kind::NumFor(_)) {
            mutated = true;
        }
        if matches!(&*st.k(), Kind::NumFor(_)) && has_single_char_string(st) {
            let table = env_get(&env, &svar)?;
            if mutated {
                if let Value::Table(t) = &table {
                    let tb = t.borrow();
                    if tb.length() == fields.len() as i128 {
                        let mut all_str = true;
                        for i in 1..=fields.len() as i128 {
                            match tb.get_num(Num::Int(Int128::from_i128(i))) {
                                Some(Value::Str(_)) => {}
                                _ => {
                                    all_str = false;
                                    break;
                                }
                            }
                        }
                        if all_str {
                            return Ok(Some(Pool {
                                var: svar,
                                accessor: accvars[0].clone(),
                                value: env,
                                nodes,
                            }));
                        }
                    }
                }
            }
        }
    }
    Ok(None)
}

fn identity_shuffle(st: &Node, env: &Env, static_: &mut Static) -> Option<(Node, Var)> {
    let (body, cond) = match &*st.k() {
        Kind::Repeat { body, cond } => (body.clone(), cond.clone()),
        _ => return None,
    };
    if body.len() != 3 {
        return None;
    }
    let (first_var, first_expr) = single_local(&body[0])?;
    let (second_var, second_expr) = single_local(&body[1])?;
    let store = &body[2];
    let (store_targets, store_exprs) = match &*store.k() {
        Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
            (targets.clone(), exprs.clone())
        }
        _ => return None,
    };
    let call1 = unparen(&first_expr);
    let call2 = unparen(&second_expr);
    let target = &store_targets[0];
    let value = unparen(&store_exprs[0]);
    let (call1_args, call2_func, call2_args, value_func, value_args) =
        match (&*call1.k(), &*call2.k(), &*value.k()) {
            (
                Kind::Call { args: a1, .. },
                Kind::Call { func: f2, args: a2 },
                Kind::Call { func: fv, args: av },
            ) => (a1.clone(), f2.clone(), a2.clone(), fv.clone(), av.clone()),
            _ => return None,
        };
    if call1_args.len() != 2 || !literal_is_one(&call1_args[0]) {
        return None;
    }
    let length = unparen(&call1_args[1]);
    let poolvar = match &*length.k() {
        Kind::UnOp { op, operand } if *op == "#" => var_of(operand)?,
        _ => return None,
    };
    if call2_args.len() != 2 {
        return None;
    }
    if var_of(&call2_args[0]).map(|v| var_eq(&v, &poolvar)) != Some(true) {
        return None;
    }
    if var_of(&call2_args[1]).map(|v| var_eq(&v, &first_var)) != Some(true) {
        return None;
    }
    let (tg_obj, tg_key) = match &*target.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    if var_of(&tg_key).map(|v| var_eq(&v, &second_var)) != Some(true) {
        return None;
    }
    if value_args.len() != 1 {
        return None;
    }
    let arg = unparen(&value_args[0]);
    let (arg_left, arg_right) = match &*arg.k() {
        Kind::BinOp { op, left, right } if *op == "-" => (left.clone(), right.clone()),
        _ => return None,
    };
    if var_of(&arg_left).map(|v| var_eq(&v, &second_var)) != Some(true) {
        return None;
    }
    if !literal_is_one(&arg_right) {
        return None;
    }
    let cond = unparen(&cond);
    let (cond_left, cond_right) = match &*cond.k() {
        Kind::BinOp { op, left, right } if *op == "==" => (left.clone(), right.clone()),
        _ => return None,
    };
    if !literal_is_zero(&cond_right) {
        return None;
    }
    match &*cond_left.k() {
        Kind::UnOp { op, operand } if *op == "#" => {
            if var_of(operand).map(|v| var_eq(&v, &poolvar)) != Some(true) {
                return None;
            }
        }
        _ => return None,
    }
    let remove = static_.expr(&call2_func, env).ok()?;
    let remove_ok = match &remove {
        Value::Native(n) => n.as_ref() == "table.remove",
        _ => false,
    };
    if !remove_ok {
        return None;
    }
    let charfn = static_.expr(&value_func, env).ok()?;
    let char_ok = match &charfn {
        Value::Native(n) => n.as_ref() == "string.char",
        _ => false,
    };
    if !char_ok {
        return None;
    }
    let pool = env_get(env, &poolvar).ok()?;
    let outvar = var_of(&tg_obj)?;
    let out = env_get(env, &outvar).ok()?;
    let (ptab, otab) = match (&pool, &out) {
        (Value::Table(p), Value::Table(o)) => (p.clone(), o.clone()),
        _ => return None,
    };
    if !otab.borrow().items.is_empty() || ptab.borrow().length() != 256 {
        return None;
    }
    for i in 1..=256i128 {
        let v = ptab.borrow().get_num(Num::Int(Int128::from_i128(i)));
        let okv = match v {
            Some(Value::Num(n)) => num_eq(n, Num::Int(Int128::from_i128(i))),
            _ => false,
        };
        if !okv {
            return None;
        }
    }
    for i in 1..=256i128 {
        let mut ch = String::new();
        ch.push((i - 1) as u8 as char);
        otab.borrow_mut()
            .put(
                TKey::Num(NumKey::from_num(Num::Int(Int128::from_i128(i)))),
                Value::Str(Rc::from(ch.as_str())),
            )
            .ok()?;
    }
    Some((store.clone(), outvar))
}

// Coded by prostone

fn find_cipher(body: &[Node]) -> Option<Decoder> {
    if body.len() < 8 {
        return None;
    }
    let scan_end = 40.min(body.len());
    for end in 0..scan_end {
        let decoderstat = &body[end];
        let (decvars, decfunc) = match &*decoderstat.k() {
            Kind::LocalFunction(l) => match l.vars.clone() {
                Some(v) => (v, l.func.clone()),
                None => continue,
            },
            _ => continue,
        };
        let (_, fvars, fbody) = match func_parts(&decfunc) {
            Some(x) => x,
            None => continue,
        };
        let fvars = match fvars {
            Some(v) => v,
            None => continue,
        };
        if fvars.len() != 2 || decvars.len() != 1 {
            continue;
        }
        let keyvar = fvars[1].clone();
        if fbody.is_empty() {
            continue;
        }
        let last = &fbody[fbody.len() - 1];
        let last_ok = match &*last.k() {
            Kind::Return { exprs } if exprs.len() == 1 => {
                var_of(&exprs[0]).map(|v| var_eq(&v, &keyvar)) == Some(true)
            }
            _ => false,
        };
        if !last_ok {
            continue;
        }
        let guard = &fbody[0];
        let (tests, blocks, orelse) = match &*guard.k() {
            Kind::If(s) => (s.tests.clone(), s.blocks.clone(), s.orelse.clone()),
            _ => continue,
        };
        if tests.len() != 1 || orelse.is_some() || blocks.is_empty() || blocks[0].len() != 1 {
            continue;
        }
        let test = &tests[0];
        let hitret = &blocks[0][0];
        let (test_obj, test_key) = match &*test.k() {
            Kind::Index { obj, key } => (obj.clone(), key.clone()),
            _ => continue,
        };
        if var_of(&test_key).map(|v| var_eq(&v, &keyvar)) != Some(true) {
            continue;
        }
        let hit_ok = match &*hitret.k() {
            Kind::Return { exprs } if exprs.len() == 1 => {
                var_of(&exprs[0]).map(|v| var_eq(&v, &keyvar)) == Some(true)
            }
            _ => false,
        };
        if !hit_ok {
            continue;
        }
        let cachevar = match var_of(&test_obj) {
            Some(v) => v,
            None => continue,
        };

        let mut static_ = Static::new();
        let env = env_new();
        let mut scaffold: Vec<Node> = Vec::new();
        let mut random_store: Option<Node> = None;
        let mut gettervar: Option<Var> = None;
        let mut private: HashSet<Option<usize>> = HashSet::new();

        let mut ok = true;
        for st in &body[..end] {
            if let Kind::Assign { targets, .. } = &*st.k() {
                if targets
                    .iter()
                    .all(|tg| matches!(&*tg.k(), Kind::Name { var: Some(_), .. }))
                {
                    for tg in targets.iter() {
                        if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                            if !env_has_local(&env, v) {
                                env_set_local(&env, v, Value::Nil);
                            }
                        }
                    }
                }
            }
            let single = single_local(st);
            if let Some((svar, sexpr)) = &single {
                let un = unparen(sexpr);
                if let Kind::Call { func, args } = &*un.k() {
                    let callee = static_.expr(func, &env).ok();
                    let is_setmt = match &callee {
                        Some(Value::Native(n)) => n.as_ref() == "setmetatable",
                        _ => false,
                    };
                    if is_setmt {
                        if args.len() != 2 {
                            ok = false;
                            break;
                        }
                        let obj = match static_.expr(&args[0], &env) {
                            Ok(v) => v,
                            Err(_) => {
                                ok = false;
                                break;
                            }
                        };
                        let mt = match static_.expr(&args[1], &env) {
                            Ok(v) => v,
                            Err(_) => {
                                ok = false;
                                break;
                            }
                        };
                        let obj_ok = match &obj {
                            Value::Table(t) => t.borrow().items.is_empty(),
                            _ => false,
                        };
                        let mut mt_ok = false;
                        let mut mt_index: Option<Value> = None;
                        if let Value::Table(t) = &mt {
                            let tb = t.borrow();
                            if tb.items.len() == 1
                                && tb.items[0].0 == TKey::Str("__index".to_string())
                            {
                                mt_ok = true;
                                mt_index = Some(tb.items[0].1.clone());
                            }
                        }
                        let cache = env_get(&env, &cachevar).ok();
                        let same = match (&mt_index, &cache) {
                            (Some(Value::Table(a)), Some(Value::Table(b))) => Rc::ptr_eq(a, b),
                            _ => false,
                        };
                        if !obj_ok || !mt_ok || !same {
                            ok = false;
                            break;
                        }
                        gettervar = Some(svar.clone());
                        env_set_local(&env, svar, Value::Unknown);
                        scaffold.push(st.clone());
                        private.insert(Some(vk(svar)));
                        continue;
                    }
                }
                if let Kind::Index { obj, key } = &*sexpr.k() {
                    if let Kind::Name { name, var } = &*obj.k() {
                        if var.is_none() && &**name == "math" && literal_is_str(key, "random") {
                            env_set_local(&env, svar, Value::Unknown);
                            continue;
                        }
                    }
                }
            }
            if matches!(&*st.k(), Kind::Repeat { .. }) {
                let identity = identity_shuffle(st, &env, &mut static_);
                let (store, _charmap) = match identity {
                    Some(x) if random_store.is_none() => x,
                    _ => {
                        ok = false;
                        break;
                    }
                };
                random_store = Some(store);
                continue;
            }
            if static_.stat(st, &env).is_err() {
                ok = false;
                break;
            }
            match &*st.k() {
                Kind::LocalFunction(l) => {
                    if let Some(v) = l.vars.as_ref().and_then(|v| v.first()) {
                        private.insert(Some(vk(v)));
                    }
                    scaffold.push(st.clone());
                }
                _ => {
                    if let Some((svar, _)) = single_local(st) {
                        let val = env_get(&env, &svar).ok();
                        if matches!(val, Some(Value::Table(_))) {
                            private.insert(Some(vk(&svar)));
                            scaffold.push(st.clone());
                        }
                    } else if let Kind::Assign { targets, .. } = &*st.k() {
                        if targets
                            .iter()
                            .any(|tg| matches!(&*tg.k(), Kind::Index { .. }))
                        {
                            scaffold.push(st.clone());
                            for tg in targets.iter() {
                                if let Kind::Index { obj, .. } = &*tg.k() {
                                    private.insert(vk_opt(&var_of(obj)));
                                }
                            }
                        }
                    }
                }
            }
        }
        if !ok {
            continue;
        }
        let gettervar = match gettervar {
            Some(v) => v,
            None => continue,
        };
        let random_store = match random_store {
            Some(s) => s,
            None => continue,
        };
        if static_.stat(decoderstat, &env).is_err() {
            continue;
        }
        let fnval = match env_get(&env, &decvars[0]) {
            Ok(v) => v,
            Err(_) => continue,
        };
        let cache = match env_get(&env, &cachevar) {
            Ok(Value::Table(t)) => t,
            _ => continue,
        };
        if !cache.borrow().items.is_empty() {
            continue;
        }
        private.insert(Some(vk(&decvars[0])));
        scaffold.push(decoderstat.clone());

        let mut function_nodes: Vec<Node> = Vec::new();
        for st in &scaffold {
            if let Kind::LocalFunction(l) = &*st.k() {
                if let Some((_, _, body)) = func_parts(&l.func) {
                    function_nodes.extend(walk_block(&body));
                }
            }
        }
        let mut defined: HashSet<usize> = HashSet::new();
        for st in &scaffold {
            if let Kind::LocalFunction(l) = &*st.k() {
                for v in local_statement_vars(st) {
                    defined.insert(vk(&v));
                }
                if let Some((_, pvars, body)) = func_parts(&l.func) {
                    if let Some(pvars) = pvars {
                        for v in pvars {
                            defined.insert(vk(&v));
                        }
                    }
                    for node in walk_block(&body) {
                        match &*node.k() {
                            Kind::Local(_)
                            | Kind::LocalFunction(_)
                            | Kind::NumFor(_)
                            | Kind::GenFor(_) => {
                                for v in local_statement_vars(&node) {
                                    defined.insert(vk(&v));
                                }
                            }
                            _ => {}
                        }
                        if let Some((_, pvars, _)) = func_parts(&node) {
                            if let Some(pvars) = pvars {
                                for v in pvars {
                                    defined.insert(vk(&v));
                                }
                            }
                        }
                    }
                }
            }
        }
        let mut free: HashSet<usize> = HashSet::new();
        for n in &function_nodes {
            if let Kind::Name { var: Some(v), .. } = &*n.k() {
                if !defined.contains(&vk(v)) {
                    free.insert(vk(v));
                }
            }
        }
        let mut written_free: HashSet<usize> = HashSet::new();
        for n in &function_nodes {
            if let Kind::Assign { targets, .. } = &*n.k() {
                for tg in targets.iter() {
                    if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                        if free.contains(&vk(v)) {
                            written_free.insert(vk(v));
                        }
                    }
                }
            }
        }
        let later_slice = &body[end + 1..];
        let later = walk_block(later_slice);
        if later.iter().any(|n| match &*n.k() {
            Kind::Name { var: Some(v), .. } => written_free.contains(&vk(v)),
            _ => false,
        }) {
            continue;
        }
        let later_assigned = assigned(later_slice);
        if later_assigned.iter().any(|v| free.contains(&vk(v))) {
            continue;
        }
        let mut scaffolding = scaffold;
        scaffolding.push(random_store);
        return Some(Decoder {
            var: decvars[0].clone(),
            func: fnval,
            static_,
            cache,
            private,
            scaffolding,
            getter: gettervar,
            values: Vec::new(),
            raw: Vec::new(),
        });
    }
    None
}

#[derive(Clone, Default)]
struct EnvMap {
    items: Vec<(Var, Value)>,
}

impl EnvMap {
    fn new() -> EnvMap {
        EnvMap { items: Vec::new() }
    }
    fn get(&self, v: &Var) -> Option<Value> {
        self.items
            .iter()
            .find(|(k, _)| Rc::ptr_eq(k, v))
            .map(|(_, val)| val.clone())
    }
    fn get_or(&self, v: &Var, default: Value) -> Value {
        self.get(v).unwrap_or(default)
    }
    fn set(&mut self, v: &Var, val: Value) {
        if let Some(slot) = self.items.iter_mut().find(|(k, _)| Rc::ptr_eq(k, v)) {
            slot.1 = val;
        } else {
            self.items.push((v.clone(), val));
        }
    }
    fn set_opt(&mut self, v: &Option<Var>, val: Value) {
        if let Some(v) = v {
            self.set(v, val);
        }
    }
}

enum EAct {
    Function {
        body: Vec<Node>,
    },
    BinOp {
        left: Node,
        right: Node,
    },
    UnOp {
        operand: Node,
    },
    Paren {
        expr: Node,
    },
    Index {
        obj: Node,
        key: Node,
    },
    Call {
        func: Node,
        args: Vec<Node>,
    },
    Method {
        obj: Node,
        args: Vec<Node>,
    },
    Table {
        fields: Vec<(FieldKind, Option<Node>, Node)>,
    },
    IfExpr {
        conds: Vec<Node>,
        values: Vec<Node>,
        orelse: Node,
    },
    Other,
}

fn expr_act(e: &Node) -> EAct {
    match &*e.k() {
        Kind::Function(f) => EAct::Function {
            body: f.body.clone(),
        },
        Kind::BinOp { left, right, .. } => EAct::BinOp {
            left: left.clone(),
            right: right.clone(),
        },
        Kind::UnOp { operand, .. } => EAct::UnOp {
            operand: operand.clone(),
        },
        Kind::Paren { expr } => EAct::Paren { expr: expr.clone() },
        Kind::Index { obj, key } => EAct::Index {
            obj: obj.clone(),
            key: key.clone(),
        },
        Kind::Call { func, args } => EAct::Call {
            func: func.clone(),
            args: args.as_ref().clone(),
        },
        Kind::Method(d) => EAct::Method {
            obj: d.obj.clone(),
            args: d.args.clone(),
        },
        Kind::Table(fields) => EAct::Table {
            fields: clone_fields(fields),
        },
        Kind::IfExpr(d) => EAct::IfExpr {
            conds: d.conds.clone(),
            values: d.values.clone(),
            orelse: d.orelse.clone(),
        },
        _ => EAct::Other,
    }
}

// Made by LeakD

struct Rewrite {
    pool: Option<Pool>,
    replacements: usize,
    calls: usize,
    skip: HashSet<u64>,
    written: HashSet<usize>,
    keys: HashMap<u64, (Node, Value)>,
}

impl Rewrite {
    fn new(pool: Option<Pool>, decoder: Option<Rc<RefCell<Decoder>>>) -> Rewrite {
        let mut skip = HashSet::new();
        if let Some(p) = &pool {
            for s in &p.nodes {
                skip.insert(s.id);
            }
        }
        if let Some(d) = &decoder {
            for s in &d.borrow().scaffolding {
                skip.insert(s.id);
            }
        }
        Rewrite {
            pool,
            replacements: 0,
            calls: 0,
            skip,
            written: HashSet::new(),
            keys: HashMap::new(),
        }
    }

    fn value(&mut self, e: &Node, env: &EnvMap) -> SResult<Value> {
        let e = unparen(e);
        if let Some((_, k)) = self.keys.get(&e.id) {
            return Ok(k.clone());
        }
        if let Kind::Number(n) = &*e.k() {
            if !num_is_finite(&n.to_num()) || num_abs_gt_2p53(&n.to_num()) {
                return Err(Flow::Unknown);
            }
        }
        if let Some(lit) = literal_val(&e) {
            return Ok(lit);
        }
        if let Kind::Name { var, .. } = &*e.k() {
            if let Some(v) = var {
                if let Some(cur) = env.get(v) {
                    if matches!(cur, Value::LostAlias) {
                        return Err(Flow::Unknown);
                    }
                }
                if self.written.contains(&vk(v)) && v.borrow().captured {
                    return Ok(Value::Unknown);
                }
                return Ok(env.get_or(v, Value::Unknown));
            }
            return Ok(Value::Unknown);
        }
        if let Kind::BinOp { op, left, right } = &*e.k() {
            if *op == "+" || *op == "-" {
                let a = self.value(left, env)?;
                let b = self.value(right, env)?;
                if let (Value::Num(x), Value::Num(y)) = (&a, &b) {
                    let r = if *op == "+" {
                        num_add(*x, *y)?
                    } else {
                        num_sub(*x, *y)?
                    };
                    return Ok(Value::Num(r));
                }
            }
        }
        Ok(Value::Unknown)
    }

    fn expr(&mut self, e: &Node, env: &mut EnvMap) -> SResult<Node> {
        let act = expr_act(e);
        match act {
            EAct::Function { body } => {
                let mut stable = EnvMap::new();
                for (v, x) in env.items.iter() {
                    if !self.written.contains(&vk(v))
                        || matches!(x, Value::Decoder(_) | Value::Getter(_))
                    {
                        stable.set(v, x.clone());
                    }
                }
                let mut body = body;
                self.block(&mut body, &mut stable)?;
                if let Kind::Function(f) = &mut *e.km() {
                    f.body = body;
                }
                Ok(e.clone())
            }
            EAct::BinOp { left, right } => {
                let l = self.expr(&left, env)?;
                let r = self.expr(&right, env)?;
                if let Kind::BinOp { left, right, .. } = &mut *e.km() {
                    *left = l;
                    *right = r;
                }
                Ok(e.clone())
            }
            EAct::UnOp { operand } => {
                let o = self.expr(&operand, env)?;
                if let Kind::UnOp { operand, .. } = &mut *e.km() {
                    *operand = o;
                }
                Ok(e.clone())
            }
            EAct::Paren { expr } => {
                let x = self.expr(&expr, env)?;
                if let Kind::Paren { expr } = &mut *e.km() {
                    *expr = x;
                }
                Ok(e.clone())
            }
            EAct::Index { obj, key } => {
                let nobj = self.expr(&obj, env)?;
                let nkey = self.expr(&key, env)?;
                if let Kind::Index { obj, key } = &mut *e.km() {
                    *obj = nobj.clone();
                    *key = nkey.clone();
                }
                let oval = self.value(&nobj, env)?;
                let kval = self.value(&nkey, env)?;
                if let Some(pool) = &self.pool {
                    if var_of(&nobj).map(|v| var_eq(&v, &pool.var)) == Some(true) {
                        if let Value::Num(kn) = &kval {
                            let tab = match env_get(&pool.value, &pool.var) {
                                Ok(Value::Table(t)) => t,
                                _ => return Err(Flow::Unknown),
                            };
                            let val = tab.borrow().get_num(*kn).ok_or(Flow::Unknown)?;
                            match val {
                                Value::Str(s) => {
                                    self.replacements += 1;
                                    return Ok(String(&s));
                                }
                                _ => return Err(Flow::Unknown),
                            }
                        }
                    }
                }
                if let Value::Getter(g) = &oval {
                    if let Value::Key(k) = &kval {
                        if Rc::ptr_eq(&g.decoder, &k.decoder) {
                            let got = k.decoder.borrow().value_for(k.value);
                            if let Some(s) = got {
                                self.replacements += 1;
                                return Ok(String(&s));
                            }
                        }
                    }
                }
                Ok(e.clone())
            }
            EAct::Call { func, args } => {
                let nfunc = self.expr(&func, env)?;
                let mut nargs = Vec::with_capacity(args.len());
                for a in &args {
                    nargs.push(self.expr(a, env)?);
                }
                if let Kind::Call { func, args } = &mut *e.km() {
                    *func = nfunc.clone();
                    *args = Box::new(nargs.clone());
                }
                let pool_accessor = match &self.pool {
                    Some(p) => var_of(&nfunc).map(|v| var_eq(&v, &p.accessor)) == Some(true),
                    None => false,
                };
                if pool_accessor {
                    if nargs.len() != 1 {
                        return Err(Flow::Unknown);
                    }
                    let arg = self.value(&nargs[0], env)?;
                    if !arg.is_num() {
                        return Err(Flow::Unknown);
                    }
                    let (pval, pacc) = {
                        let p = self.pool.as_ref().unwrap();
                        (p.value.clone(), p.accessor.clone())
                    };
                    let fnval = env_get(&pval, &pacc)?;
                    let val = Static::new().call(&fnval, vec![arg])?;
                    match val {
                        Value::Str(s) => {
                            self.replacements += 1;
                            return Ok(String(&s));
                        }
                        _ => return Err(Flow::Unknown),
                    }
                }
                let fnv = self.value(&nfunc, env)?;
                if let Value::Decoder(d) = fnv {
                    if nargs.len() != 2 {
                        return Err(Flow::Unknown);
                    }
                    let raw = self.value(&nargs[0], env)?;
                    let keyv = self.value(&nargs[1], env)?;
                    let key = d.borrow_mut().decode(&raw, &keyv)?;
                    self.calls += 1;
                    let node = Number(key);
                    self.keys.insert(
                        node.id,
                        (
                            node.clone(),
                            Value::Key(Rc::new(KeyObj {
                                value: key,
                                decoder: d.clone(),
                            })),
                        ),
                    );
                    return Ok(node);
                }
                Ok(e.clone())
            }
            EAct::Method { obj, args } => {
                let nobj = self.expr(&obj, env)?;
                let mut nargs = Vec::with_capacity(args.len());
                for a in &args {
                    nargs.push(self.expr(a, env)?);
                }
                if let Kind::Method(d) = &mut *e.km() {
                    d.obj = nobj;
                    d.args = nargs;
                }
                Ok(e.clone())
            }
            EAct::Table { fields } => {
                let mut out: Vec<(FieldKind, Option<Node>, Node)> =
                    Vec::with_capacity(fields.len());
                for (kind, key, val) in fields {
                    let k = if kind == FieldKind::Expr {
                        match &key {
                            Some(k) => Some(self.expr(k, env)?),
                            None => None,
                        }
                    } else {
                        key
                    };
                    let v = self.expr(&val, env)?;
                    out.push((kind, k, v));
                }
                if let Kind::Table(fields) = &mut *e.km() {
                    *fields = out
                        .into_iter()
                        .map(|(k, key, v)| Field(k, key, v))
                        .collect();
                }
                Ok(e.clone())
            }
            EAct::IfExpr {
                conds,
                values,
                orelse,
            } => {
                let mut nc = Vec::with_capacity(conds.len());
                for c in &conds {
                    nc.push(self.expr(c, env)?);
                }
                let mut nv = Vec::with_capacity(values.len());
                for v in &values {
                    nv.push(self.expr(v, env)?);
                }
                let no = self.expr(&orelse, env)?;
                if let Kind::IfExpr(d) = &mut *e.km() {
                    let d = &mut **d;
                    d.conds = nc;
                    d.values = nv;
                    d.orelse = no;
                }
                Ok(e.clone())
            }
            EAct::Other => Ok(e.clone()),
        }
    }

    fn check(&mut self, e: &Node, env: &mut EnvMap) -> SResult<()> {
        if matches!(&*e.k(), Kind::Function(_)) {
            return Ok(());
        }
        if let Kind::Name { .. } = &*e.k() {
            if matches!(self.value(e, env)?, Value::Decoder(_) | Value::Getter(_)) {
                return Err(Flow::Unknown);
            }
        }
        let children = e.k().children();
        for child in children {
            self.check(&child, env)?;
        }
        Ok(())
    }

    fn block(&mut self, body: &mut Vec<Node>, env: &mut EnvMap) -> SResult<()> {
        let stmts = std::mem::take(body);
        let mut out: Vec<Node> = Vec::with_capacity(stmts.len());
        for s in stmts {
            if self.skip.contains(&s.id) {
                out.push(s);
                continue;
            }
            let act = stat_act(&s);
            match act {
                SAct::Local { vars, exprs } => {
                    let mut newexprs = Vec::with_capacity(exprs.len());
                    for e in &exprs {
                        newexprs.push(self.expr(e, env)?);
                    }
                    let mut vals = Vec::with_capacity(newexprs.len());
                    for e in &newexprs {
                        vals.push(self.value(e, env)?);
                    }
                    for i in 0..newexprs.len() {
                        if matches!(vals[i], Value::Decoder(_) | Value::Getter(_)) {
                            newexprs[i] = Nil();
                        } else {
                            let e = newexprs[i].clone();
                            self.check(&e, env)?;
                        }
                    }
                    if let Kind::Local(l) = &mut *s.km() {
                        l.exprs = newexprs;
                    }
                    for (i, v) in vars.iter().enumerate() {
                        let val = vals.get(i).cloned().unwrap_or(Value::Unknown);
                        env.set(v, val);
                    }
                }
                SAct::Assign { targets, exprs } => {
                    let mut newexprs = Vec::with_capacity(exprs.len());
                    for e in &exprs {
                        newexprs.push(self.expr(e, env)?);
                    }
                    let mut vals = Vec::with_capacity(newexprs.len());
                    for e in &newexprs {
                        vals.push(self.value(e, env)?);
                    }
                    if targets.len() == 1 && vals.len() == 1 {
                        if let Kind::Name { var, .. } = &*targets[0].k() {
                            if matches!(vals[0], Value::Decoder(_) | Value::Getter(_)) {
                                if var.is_none() {
                                    return Err(Flow::Unknown);
                                }
                                env.set_opt(var, vals[0].clone());
                                if let Kind::Assign { exprs, .. } = &mut *s.km() {
                                    *exprs = Rc::new(newexprs);
                                }
                                continue;
                            }
                        }
                    }
                    for e in &newexprs {
                        self.check(e, env)?;
                    }
                    let ntargets = targets.clone();
                    for (i, tg) in targets.iter().enumerate().take(ntargets.len()) {
                        enum TargetAct {
                            Name(Option<Var>),
                            Index(Node, Node),
                            Other,
                        }
                        let ta = match &*tg.k() {
                            Kind::Name { var, .. } => TargetAct::Name(var.clone()),
                            Kind::Index { obj, key } => TargetAct::Index(obj.clone(), key.clone()),
                            _ => TargetAct::Other,
                        };
                        match ta {
                            TargetAct::Name(var) => {
                                if var.is_some() {
                                    let val = if targets.len() == vals.len() {
                                        vals[i].clone()
                                    } else {
                                        Value::Unknown
                                    };
                                    env.set_opt(&var, val);
                                }
                            }
                            TargetAct::Index(obj, key) => {
                                let no = self.expr(&obj, env)?;
                                let nk = self.expr(&key, env)?;
                                self.check(&no, env)?;
                                self.check(&nk, env)?;
                                if let Kind::Index { obj, key } = &mut *ntargets[i].km() {
                                    *obj = no;
                                    *key = nk;
                                }
                            }
                            TargetAct::Other => {}
                        }
                    }
                    if let Kind::Assign { targets, exprs } = &mut *s.km() {
                        *targets = Rc::new(ntargets);
                        *exprs = Rc::new(newexprs);
                    }
                }
                SAct::Compound { target, expr } => {
                    let ne = self.expr(&expr, env)?;
                    if let Kind::CompoundAssign { expr, .. } = &mut *s.km() {
                        *expr = ne;
                    }
                    if let Kind::Name { var, .. } = &*target.k() {
                        env.set_opt(var, Value::Unknown);
                    }
                }
                SAct::CallStat { call } => {
                    let nc = self.expr(&call, env)?;
                    if let Kind::CallStat { call } = &mut *s.km() {
                        *call = nc.clone();
                    }
                    if literal_val(&nc).is_some() {
                        continue;
                    }
                    self.check(&nc, env)?;
                }
                SAct::Return { exprs } => {
                    let mut newexprs = Vec::with_capacity(exprs.len());
                    for e in &exprs {
                        newexprs.push(self.expr(e, env)?);
                    }
                    for e in &newexprs {
                        self.check(e, env)?;
                    }
                    if let Kind::Return { exprs } = &mut *s.km() {
                        *exprs = newexprs;
                    }
                }
                SAct::LocalFunction { vars, func } => {
                    let nf = self.expr(&func, env)?;
                    if let Kind::LocalFunction(l) = &mut *s.km() {
                        l.func = nf;
                    }
                    match vars.first() {
                        Some(v) => env.set(v, Value::Unknown),
                        None => return Err(Flow::Unknown),
                    }
                }
                SAct::FunctionStat { target, func } => {
                    let ntarget = target.clone();
                    let index_parts = match &*target.k() {
                        Kind::Index { obj, key } => Some((obj.clone(), key.clone())),
                        _ => None,
                    };
                    if let Some((obj, key)) = index_parts {
                        let no = self.expr(&obj, env)?;
                        let nk = self.expr(&key, env)?;
                        if let Kind::Index { obj, key } = &mut *ntarget.km() {
                            *obj = no;
                            *key = nk;
                        }
                    }
                    let nf = self.expr(&func, env)?;
                    if let Kind::FunctionStat { target, func, .. } = &mut *s.km() {
                        *target = ntarget;
                        *func = nf;
                    }
                    if let Kind::Name { var, .. } = &*target.k() {
                        env.set_opt(var, Value::Unknown);
                    }
                }
                SAct::If {
                    tests,
                    blocks,
                    orelse,
                } => {
                    let mut ntests = Vec::with_capacity(tests.len());
                    for t in &tests {
                        ntests.push(self.expr(t, env)?);
                    }
                    let mut nblocks = Vec::with_capacity(blocks.len());
                    let mut branches: Vec<EnvMap> = Vec::new();
                    for mut b in blocks {
                        let mut state = env.clone();
                        self.block(&mut b, &mut state)?;
                        branches.push(state);
                        nblocks.push(b);
                    }
                    let mut norelse: Option<Vec<Node>> = None;
                    if let Some(mut o) = orelse {
                        let mut state = env.clone();
                        self.block(&mut o, &mut state)?;
                        branches.push(state);
                        norelse = Some(o);
                    } else {
                        branches.push(env.clone());
                    }
                    let keys: Vec<Var> = env.items.iter().map(|(v, _)| v.clone()).collect();
                    for v in keys {
                        let vals: Vec<Value> = branches
                            .iter()
                            .map(|st| st.get_or(&v, Value::Unknown))
                            .collect();
                        let same = vals[1..].iter().all(|x| same_value(&vals[0], x));
                        if !same
                            && vals.iter().any(|x| {
                                matches!(x, Value::Decoder(_) | Value::Getter(_) | Value::LostAlias)
                            })
                        {
                            env.set(&v, Value::LostAlias);
                        } else if same {
                            env.set(&v, vals[0].clone());
                        } else {
                            env.set(&v, Value::Unknown);
                        }
                    }
                    if let Kind::If(st) = &mut *s.km() {
                        st.tests = ntests;
                        st.blocks = nblocks;
                        st.orelse = norelse;
                    }
                }
                SAct::NumFor {
                    var,
                    start,
                    stop,
                    step,
                    body,
                } => {
                    let mut assigned = assigned(&body);
                    let mut lost: HashSet<usize> = HashSet::new();
                    for v in &assigned {
                        if let Some(cur) = env.get(v) {
                            if matches!(
                                cur,
                                Value::Decoder(_) | Value::Getter(_) | Value::LostAlias
                            ) {
                                lost.insert(vk(v));
                            }
                        }
                    }
                    let mut state = EnvMap::new();
                    for (v, x) in env.items.iter() {
                        if !assigned.iter().any(|a| Rc::ptr_eq(a, v)) {
                            state.set(v, x.clone());
                        }
                    }
                    for v in &assigned {
                        if lost.contains(&vk(v)) {
                            state.set(v, Value::LostAlias);
                        }
                    }
                    let ns = self.expr(&start, env)?;
                    let nx = self.expr(&stop, env)?;
                    let nstep = match &step {
                        Some(st) => Some(self.expr(st, env)?),
                        None => None,
                    };
                    let mut body = body;
                    self.block(&mut body, &mut state)?;
                    for v in &mut assigned {
                        let lostv = lost.contains(&vk(v))
                            || matches!(
                                state.get(v),
                                Some(Value::Decoder(_))
                                    | Some(Value::Getter(_))
                                    | Some(Value::LostAlias)
                            );
                        env.set(
                            v,
                            if lostv {
                                Value::LostAlias
                            } else {
                                Value::Unknown
                            },
                        );
                    }
                    if let Kind::NumFor(st) = &mut *s.km() {
                        st.start = ns;
                        st.stop = nx;
                        st.step = nstep;
                        st.body = body;
                        if var.is_some() {}
                    }
                }
                SAct::GenFor { exprs, body } => {
                    let mut assigned = assigned(&body);
                    let mut lost: HashSet<usize> = HashSet::new();
                    for v in &assigned {
                        if let Some(cur) = env.get(v) {
                            if matches!(
                                cur,
                                Value::Decoder(_) | Value::Getter(_) | Value::LostAlias
                            ) {
                                lost.insert(vk(v));
                            }
                        }
                    }
                    let mut state = EnvMap::new();
                    for (v, x) in env.items.iter() {
                        if !assigned.iter().any(|a| Rc::ptr_eq(a, v)) {
                            state.set(v, x.clone());
                        }
                    }
                    for v in &assigned {
                        if lost.contains(&vk(v)) {
                            state.set(v, Value::LostAlias);
                        }
                    }
                    let mut nexprs = Vec::with_capacity(exprs.len());
                    for e in &exprs {
                        nexprs.push(self.expr(e, env)?);
                    }
                    let mut body = body;
                    self.block(&mut body, &mut state)?;
                    for v in &mut assigned {
                        let lostv = lost.contains(&vk(v))
                            || matches!(
                                state.get(v),
                                Some(Value::Decoder(_))
                                    | Some(Value::Getter(_))
                                    | Some(Value::LostAlias)
                            );
                        env.set(
                            v,
                            if lostv {
                                Value::LostAlias
                            } else {
                                Value::Unknown
                            },
                        );
                    }
                    if let Kind::GenFor(st) = &mut *s.km() {
                        st.exprs = nexprs;
                        st.body = body;
                    }
                }
                SAct::While { cond, body } => {
                    let mut assigned = assigned(&body);
                    let mut lost: HashSet<usize> = HashSet::new();
                    for v in &assigned {
                        if let Some(cur) = env.get(v) {
                            if matches!(
                                cur,
                                Value::Decoder(_) | Value::Getter(_) | Value::LostAlias
                            ) {
                                lost.insert(vk(v));
                            }
                        }
                    }
                    let mut state = EnvMap::new();
                    for (v, x) in env.items.iter() {
                        if !assigned.iter().any(|a| Rc::ptr_eq(a, v)) {
                            state.set(v, x.clone());
                        }
                    }
                    for v in &assigned {
                        if lost.contains(&vk(v)) {
                            state.set(v, Value::LostAlias);
                        }
                    }
                    let nc = self.expr(&cond, &mut state)?;
                    let mut body = body;
                    self.block(&mut body, &mut state)?;
                    for v in &mut assigned {
                        let lostv = lost.contains(&vk(v))
                            || matches!(
                                state.get(v),
                                Some(Value::Decoder(_))
                                    | Some(Value::Getter(_))
                                    | Some(Value::LostAlias)
                            );
                        env.set(
                            v,
                            if lostv {
                                Value::LostAlias
                            } else {
                                Value::Unknown
                            },
                        );
                    }
                    if let Kind::While { cond, body: b } = &mut *s.km() {
                        *cond = nc;
                        *b = Box::new(body);
                    }
                }
                SAct::Repeat { body, cond } => {
                    let mut assigned = assigned(&body);
                    let mut lost: HashSet<usize> = HashSet::new();
                    for v in &assigned {
                        if let Some(cur) = env.get(v) {
                            if matches!(
                                cur,
                                Value::Decoder(_) | Value::Getter(_) | Value::LostAlias
                            ) {
                                lost.insert(vk(v));
                            }
                        }
                    }
                    let mut state = EnvMap::new();
                    for (v, x) in env.items.iter() {
                        if !assigned.iter().any(|a| Rc::ptr_eq(a, v)) {
                            state.set(v, x.clone());
                        }
                    }
                    for v in &assigned {
                        if lost.contains(&vk(v)) {
                            state.set(v, Value::LostAlias);
                        }
                    }
                    let mut body = body;
                    self.block(&mut body, &mut state)?;
                    let nc = self.expr(&cond, &mut state)?;
                    for v in &mut assigned {
                        let lostv = lost.contains(&vk(v))
                            || matches!(
                                state.get(v),
                                Some(Value::Decoder(_))
                                    | Some(Value::Getter(_))
                                    | Some(Value::LostAlias)
                            );
                        env.set(
                            v,
                            if lostv {
                                Value::LostAlias
                            } else {
                                Value::Unknown
                            },
                        );
                    }
                    if let Kind::Repeat { body: b, cond } = &mut *s.km() {
                        *b = Box::new(body);
                        *cond = nc;
                    }
                }
                SAct::Do { body } => {
                    let mut assigned = assigned(&body);
                    let mut lost: HashSet<usize> = HashSet::new();
                    for v in &assigned {
                        if let Some(cur) = env.get(v) {
                            if matches!(
                                cur,
                                Value::Decoder(_) | Value::Getter(_) | Value::LostAlias
                            ) {
                                lost.insert(vk(v));
                            }
                        }
                    }
                    let mut state = EnvMap::new();
                    for (v, x) in env.items.iter() {
                        if !assigned.iter().any(|a| Rc::ptr_eq(a, v)) {
                            state.set(v, x.clone());
                        }
                    }
                    for v in &assigned {
                        if lost.contains(&vk(v)) {
                            state.set(v, Value::LostAlias);
                        }
                    }
                    let mut body = body;
                    self.block(&mut body, &mut state)?;
                    for v in &mut assigned {
                        let lostv = lost.contains(&vk(v))
                            || matches!(
                                state.get(v),
                                Some(Value::Decoder(_))
                                    | Some(Value::Getter(_))
                                    | Some(Value::LostAlias)
                            );
                        env.set(
                            v,
                            if lostv {
                                Value::LostAlias
                            } else {
                                Value::Unknown
                            },
                        );
                    }
                    if let Kind::Do { body: b } = &mut *s.km() {
                        *b = body;
                    }
                }
                SAct::Other => {}
            }
            out.push(s);
        }
        *body = out;
        Ok(())
    }
}

// by prostone

enum SAct {
    Local {
        vars: Vec<Var>,
        exprs: Vec<Node>,
    },
    Assign {
        targets: Vec<Node>,
        exprs: Vec<Node>,
    },
    Compound {
        target: Node,
        expr: Node,
    },
    CallStat {
        call: Node,
    },
    Return {
        exprs: Vec<Node>,
    },
    LocalFunction {
        vars: Vec<Var>,
        func: Node,
    },
    FunctionStat {
        target: Node,
        func: Node,
    },
    If {
        tests: Vec<Node>,
        blocks: Vec<Vec<Node>>,
        orelse: Option<Vec<Node>>,
    },
    NumFor {
        var: Option<Var>,
        start: Node,
        stop: Node,
        step: Option<Node>,
        body: Vec<Node>,
    },
    GenFor {
        exprs: Vec<Node>,
        body: Vec<Node>,
    },
    While {
        cond: Node,
        body: Vec<Node>,
    },
    Repeat {
        body: Vec<Node>,
        cond: Node,
    },
    Do {
        body: Vec<Node>,
    },
    Other,
}

fn stat_act(s: &Node) -> SAct {
    match &*s.k() {
        Kind::Local(l) => SAct::Local {
            vars: l.vars.clone().unwrap_or_default(),
            exprs: l.exprs.clone(),
        },
        Kind::Assign { targets, exprs } => SAct::Assign {
            targets: (**targets).clone(),
            exprs: (**exprs).clone(),
        },
        Kind::CompoundAssign { target, expr, .. } => SAct::Compound {
            target: target.clone(),
            expr: expr.clone(),
        },
        Kind::CallStat { call } => SAct::CallStat { call: call.clone() },
        Kind::Return { exprs } => SAct::Return {
            exprs: exprs.clone(),
        },
        Kind::LocalFunction(l) => SAct::LocalFunction {
            vars: l.vars.clone().unwrap_or_default(),
            func: l.func.clone(),
        },
        Kind::FunctionStat { target, func, .. } => SAct::FunctionStat {
            target: target.clone(),
            func: func.clone(),
        },
        Kind::If(st) => SAct::If {
            tests: st.tests.clone(),
            blocks: st.blocks.clone(),
            orelse: st.orelse.clone(),
        },
        Kind::NumFor(st) => SAct::NumFor {
            var: st.vars.as_ref().and_then(|v| v.first().cloned()),
            start: st.start.clone(),
            stop: st.stop.clone(),
            step: st.step.clone(),
            body: st.body.clone(),
        },
        Kind::GenFor(st) => SAct::GenFor {
            exprs: st.exprs.clone(),
            body: st.body.clone(),
        },
        Kind::While { cond, body } => SAct::While {
            cond: cond.clone(),
            body: body.as_ref().clone(),
        },
        Kind::Repeat { body, cond } => SAct::Repeat {
            body: body.as_ref().clone(),
            cond: cond.clone(),
        },
        Kind::Do { body } => SAct::Do { body: body.clone() },
        _ => SAct::Other,
    }
}

fn assigned(body: &[Node]) -> Vec<Var> {
    let mut out: Vec<Var> = Vec::new();
    for n in walk_block(body) {
        let targets: Vec<Node> = match &*n.k() {
            Kind::Assign { targets, .. } => (**targets).clone(),
            Kind::CompoundAssign { target, .. } => vec![target.clone()],
            Kind::FunctionStat { target, .. } => vec![target.clone()],
            _ => continue,
        };
        for tg in targets {
            if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                if !out.iter().any(|x| Rc::ptr_eq(x, v)) {
                    out.push(v.clone());
                }
            }
        }
    }
    out
}

fn reads_writes(body: &[Node]) -> (HashMap<usize, usize>, HashMap<usize, usize>) {
    let mut reads: HashMap<usize, usize> = HashMap::new();
    let mut writes: HashMap<usize, usize> = HashMap::new();
    let mut targets: HashSet<u64> = HashSet::new();
    for n in walk_block(body) {
        let ts: Vec<Node> = match &*n.k() {
            Kind::Assign { targets, .. } => (**targets).clone(),
            Kind::CompoundAssign { target, .. } => vec![target.clone()],
            Kind::FunctionStat { target, .. } => vec![target.clone()],
            _ => continue,
        };
        for x in ts {
            if let Kind::Name { var, .. } = &*x.k() {
                targets.insert(x.id);
                if let Some(v) = var {
                    *writes.entry(vk(v)).or_insert(0) += 1;
                }
            }
        }
    }
    for n in walk_block(body) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if !targets.contains(&n.id) {
                *reads.entry(vk(v)).or_insert(0) += 1;
            }
        }
    }
    (reads, writes)
}

#[derive(Clone)]
enum Slot {
    Body,
    IfBlock(usize),
    IfElse,
}

#[derive(Clone)]
struct BlockRef {
    owner: Option<Node>,
    slot: Slot,
}

impl BlockRef {
    fn root() -> BlockRef {
        BlockRef {
            owner: None,
            slot: Slot::Body,
        }
    }
    fn owned(owner: Node, slot: Slot) -> BlockRef {
        BlockRef {
            owner: Some(owner),
            slot,
        }
    }
    fn len_of(&self, work: &[Node]) -> usize {
        match (&self.owner, &self.slot) {
            (None, _) => work.len(),
            (Some(n), slot) => {
                let k = n.k();
                match (&*k, slot) {
                    (Kind::Function(f), Slot::Body) => f.body.len(),
                    (Kind::Do { body }, Slot::Body) => body.len(),
                    (Kind::While { body, .. }, Slot::Body) => body.len(),
                    (Kind::Repeat { body, .. }, Slot::Body) => body.len(),
                    (Kind::NumFor(s), Slot::Body) => s.body.len(),
                    (Kind::GenFor(s), Slot::Body) => s.body.len(),
                    (Kind::If(s), Slot::IfBlock(i)) => {
                        s.blocks.get(*i).map(|b| b.len()).unwrap_or(0)
                    }
                    (Kind::If(s), Slot::IfElse) => s.orelse.as_ref().map(|b| b.len()).unwrap_or(0),
                    _ => 0,
                }
            }
        }
    }
    fn with<R>(&self, work: &[Node], f: impl FnOnce(&[Node]) -> R) -> R {
        match (&self.owner, &self.slot) {
            (None, _) => f(work),
            (Some(n), slot) => {
                let k = n.k();
                let empty: &[Node] = &[];
                match (&*k, slot) {
                    (Kind::Function(fd), Slot::Body) => f(&fd.body),
                    (Kind::Do { body }, Slot::Body) => f(body),
                    (Kind::While { body, .. }, Slot::Body) => f(body),
                    (Kind::Repeat { body, .. }, Slot::Body) => f(body),
                    (Kind::NumFor(s), Slot::Body) => f(&s.body),
                    (Kind::GenFor(s), Slot::Body) => f(&s.body),
                    (Kind::If(s), Slot::IfBlock(i)) => {
                        f(s.blocks.get(*i).map(|b| b.as_slice()).unwrap_or(empty))
                    }
                    (Kind::If(s), Slot::IfElse) => {
                        f(s.orelse.as_ref().map(|b| b.as_slice()).unwrap_or(empty))
                    }
                    _ => f(empty),
                }
            }
        }
    }
}

fn collect_lists(body: &[Node]) -> Vec<BlockRef> {
    let mut out = vec![BlockRef::root()];
    for n in walk_block(body) {
        match &*n.k() {
            Kind::Function(_) => out.push(BlockRef::owned(n.clone(), Slot::Body)),
            Kind::While { .. }
            | Kind::Repeat { .. }
            | Kind::NumFor(_)
            | Kind::GenFor(_)
            | Kind::Do { .. } => out.push(BlockRef::owned(n.clone(), Slot::Body)),
            Kind::If(s) => {
                for i in 0..s.blocks.len() {
                    out.push(BlockRef::owned(n.clone(), Slot::IfBlock(i)));
                }
                if s.orelse.is_some() {
                    out.push(BlockRef::owned(n.clone(), Slot::IfElse));
                }
            }
            _ => {}
        }
    }
    out
}

fn retain_ids(block: &mut Vec<Node>, ids: &HashSet<u64>) {
    block.retain(|s| !ids.contains(&s.id));
}

fn filter_node(n: &Node, ids: &HashSet<u64>) {
    for c in n.k().children() {
        filter_node(&c, ids);
    }
    match &mut *n.km() {
        Kind::Function(f) => retain_ids(&mut f.body, ids),
        Kind::Do { body } => retain_ids(body, ids),
        Kind::While { body, .. } => retain_ids(body, ids),
        Kind::Repeat { body, .. } => retain_ids(body, ids),
        Kind::NumFor(s) => retain_ids(&mut s.body, ids),
        Kind::GenFor(s) => retain_ids(&mut s.body, ids),
        Kind::If(s) => {
            for b in &mut s.blocks {
                retain_ids(b, ids);
            }
            if let Some(o) = &mut s.orelse {
                retain_ids(o, ids);
            }
        }
        _ => {}
    }
}

fn remove_ids(body: &mut Vec<Node>, ids: &HashSet<u64>) {
    for s in body.iter() {
        filter_node(s, ids);
    }
    retain_ids(body, ids);
}

fn dead_pass_node(
    n: &Node,
    reads: &HashMap<usize, usize>,
    allowed: &HashSet<Option<usize>>,
) -> bool {
    let mut changed = false;
    for c in n.k().children() {
        changed |= dead_pass_node(&c, reads, allowed);
    }
    match &mut *n.km() {
        Kind::Function(f) => changed |= dead_pass(&mut f.body, reads, allowed),
        Kind::Do { body } => changed |= dead_pass(body, reads, allowed),
        Kind::While { body, .. } => changed |= dead_pass(body, reads, allowed),
        Kind::Repeat { body, .. } => changed |= dead_pass(body, reads, allowed),
        Kind::NumFor(s) => changed |= dead_pass(&mut s.body, reads, allowed),
        Kind::GenFor(s) => changed |= dead_pass(&mut s.body, reads, allowed),
        Kind::If(s) => {
            for b in &mut s.blocks {
                changed |= dead_pass(b, reads, allowed);
            }
            if let Some(o) = &mut s.orelse {
                changed |= dead_pass(o, reads, allowed);
            }
        }
        _ => {}
    }
    changed
}

fn dead_pass(
    block: &mut Vec<Node>,
    reads: &HashMap<usize, usize>,
    allowed: &HashSet<Option<usize>>,
) -> bool {
    let stmts = std::mem::take(block);
    let mut out = Vec::with_capacity(stmts.len());
    let mut changed = false;
    for s in stmts {
        if let Some((v, expr)) = single_local(&s) {
            let unused = reads.get(&vk(&v)).copied().unwrap_or(0) == 0;
            if unused
                && (literal_val(&expr).is_some()
                    || allowed.contains(&vk_opt(&var_of(&expr)))
                    || empty_table(&expr))
            {
                changed = true;
                continue;
            }
        }
        if let Kind::Assign { targets, exprs } = &*s.k() {
            if targets.len() == 1 && exprs.len() == 1 {
                if let Kind::Name { var: Some(v), .. } = &*targets[0].k() {
                    let unused = reads.get(&vk(v)).copied().unwrap_or(0) == 0;
                    if unused
                        && (literal_val(&exprs[0]).is_some()
                            || allowed.contains(&vk_opt(&var_of(&exprs[0])))
                            || empty_table(&exprs[0]))
                    {
                        changed = true;
                        continue;
                    }
                }
            }
        }
        out.push(s);
    }
    for s in &out {
        changed |= dead_pass_node(s, reads, allowed);
    }
    *block = out;
    changed
}

fn dead_aliases(body: &mut Vec<Node>, allowed: &HashSet<Option<usize>>) {
    loop {
        let (reads, _writes) = reads_writes(body);
        let changed = dead_pass(body, &reads, allowed);
        if !changed {
            break;
        }
    }
}

fn drop_node(n: &Node, names: &HashMap<usize, HashSet<u64>>, getter: &Var) {
    for c in n.k().children() {
        drop_node(&c, names, getter);
    }
    match &mut *n.km() {
        Kind::Function(f) => drop_pass(&mut f.body, names, getter),
        Kind::Do { body } => drop_pass(body, names, getter),
        Kind::While { body, .. } => drop_pass(body, names, getter),
        Kind::Repeat { body, .. } => drop_pass(body, names, getter),
        Kind::NumFor(s) => drop_pass(&mut s.body, names, getter),
        Kind::GenFor(s) => drop_pass(&mut s.body, names, getter),
        Kind::If(s) => {
            for b in &mut s.blocks {
                drop_pass(b, names, getter);
            }
            if let Some(o) = &mut s.orelse {
                drop_pass(o, names, getter);
            }
        }
        _ => {}
    }
}

fn drop_pass(block: &mut Vec<Node>, names: &HashMap<usize, HashSet<u64>>, getter: &Var) {
    let snapshot = block.clone();
    for (i, st) in snapshot.iter().enumerate() {
        let (targets, exprs) = match &*st.k() {
            Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                (targets.clone(), exprs.clone())
            }
            _ => continue,
        };
        if var_of(&exprs[0]).map(|v| var_eq(&v, getter)) != Some(true) {
            continue;
        }
        let target = &targets[0];
        let (tobj, tkey) = match &*target.k() {
            Kind::Index { obj, key } => (obj.clone(), key.clone()),
            _ => continue,
        };
        let tv = match &*tobj.k() {
            Kind::Name { var, .. } => var.clone(),
            _ => continue,
        };
        if !matches!(&*tkey.k(), Kind::Number(_)) {
            continue;
        }
        let tv = match tv {
            Some(v) => v,
            None => continue,
        };
        let upto = i.min(block.len());
        let decl = block[..upto]
            .iter()
            .find(|x| match single_local(x) {
                Some((v, _)) => Rc::ptr_eq(&v, &tv),
                None => false,
            })
            .cloned();
        let decl = match decl {
            Some(d) => d,
            None => continue,
        };
        let decl_expr = single_local(&decl).map(|(_, e)| e).unwrap_or_else(Nil);
        let call = unparen(&decl_expr);
        let call_ok = match &*call.k() {
            Kind::Call { func, .. } => global_member(func, "table", "pack"),
            _ => false,
        };
        if !call_ok {
            continue;
        }
        let mut allowed: HashSet<u64> = HashSet::new();
        allowed.insert(tobj.id);
        let decl_idx = match block.iter().position(|x| x.id == decl.id) {
            Some(p) => p,
            None => continue,
        };
        let hi = i.min(block.len());
        if decl_idx + 1 <= hi {
            for earlier in &block[decl_idx + 1..hi] {
                for n in walk_block(std::slice::from_ref(earlier)) {
                    if let Kind::Call { func, args } = &*n.k() {
                        if global_member(func, "table", "unpack") && !args.is_empty() {
                            if var_of(&args[0]).map(|v| var_eq(&v, &tv)) == Some(true) {
                                allowed.insert(unparen(&args[0]).id);
                            }
                        }
                    }
                    if let Kind::Index { obj, key } = &*n.k() {
                        if var_of(obj).map(|v| var_eq(&v, &tv)) == Some(true)
                            && literal_is_str(key, "n")
                        {
                            allowed.insert(unparen(obj).id);
                        }
                    }
                }
            }
        }
        let var_names = names.get(&vk(&tv)).cloned().unwrap_or_default();
        if var_names.is_subset(&allowed) {
            if let Some(pos) = block.iter().position(|x| x.id == st.id) {
                block.remove(pos);
            }
        }
    }
    for s in block.iter() {
        drop_node(s, names, getter);
    }
}

// Powered by LeakD

fn drop_cache_saves(body: &mut Vec<Node>, getter: &Var) {
    let mut names: HashMap<usize, HashSet<u64>> = HashMap::new();
    for n in walk_block(body) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            names.entry(vk(v)).or_default().insert(n.id);
        }
    }
    let stmts = std::mem::take(body);
    let mut b = stmts;
    drop_pass(&mut b, &names, getter);
    *body = b;
}

fn escape_after_removal(
    body: &[Node],
    ids: &HashSet<u64>,
    private: &HashSet<Option<usize>>,
) -> bool {
    let clone: Vec<Node> = body.iter().map(fresh_copy).collect();
    let old = walk_block(body);
    let new = walk_block(&clone);
    let mut mapped: HashSet<u64> = HashSet::new();
    for (a, b) in old.iter().zip(new.iter()) {
        if ids.contains(&a.id) {
            mapped.insert(b.id);
        }
    }
    let mut clone = clone;
    remove_ids(&mut clone, &mapped);
    let mut targets: HashSet<u64> = HashSet::new();
    for n in walk_block(&clone) {
        if let Kind::Assign { targets: ts, .. } = &*n.k() {
            for tg in ts.iter() {
                if matches!(&*tg.k(), Kind::Name { .. }) {
                    targets.insert(tg.id);
                }
            }
        }
    }
    for n in walk_block(&clone) {
        if let Kind::Name { var, .. } = &*n.k() {
            if private.contains(&vk_opt(var)) && !targets.contains(&n.id) {
                return true;
            }
        }
    }
    false
}

fn pool_ownership(work: &mut Vec<Node>, pool: &mut Pool) -> SResult<()> {
    let mut owned: HashSet<u64> = HashSet::new();
    for st in &pool.nodes {
        for n in walk_block(std::slice::from_ref(st)) {
            owned.insert(n.id);
        }
    }
    for n in walk_block(work) {
        if owned.contains(&n.id) {
            continue;
        }
        let targets: Vec<Node> = match &*n.k() {
            Kind::Assign { targets, .. } => (**targets).clone(),
            Kind::CompoundAssign { target, .. } => vec![target.clone()],
            Kind::FunctionStat { target, .. } => vec![target.clone()],
            _ => Vec::new(),
        };
        for tg in targets {
            if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                if Rc::ptr_eq(v, &pool.var) || Rc::ptr_eq(v, &pool.accessor) {
                    return Err(Flow::Unknown);
                }
            }
            if let Kind::Index { obj, .. } = &*tg.k() {
                if var_of(obj).map(|v| var_eq(&v, &pool.var)) == Some(true) {
                    return Err(Flow::Unknown);
                }
            }
        }
    }
    let mut externally_used: HashSet<Option<usize>> = HashSet::new();
    for n in walk_block(work) {
        if !owned.contains(&n.id) {
            if let Kind::Name { var, .. } = &*n.k() {
                externally_used.insert(vk_opt(var));
            }
        }
    }
    let pool_var_key = vk(&pool.var);
    pool.nodes.retain(|s| {
        let keep = match &*s.k() {
            Kind::Local(l) => {
                let vars = l.vars.clone().unwrap_or_default();
                let any_ext = vars.iter().any(|v| externally_used.contains(&Some(vk(v))));
                !(any_ext && !vars.iter().any(|v| vk(v) == pool_var_key))
            }
            _ => true,
        };
        keep
    });
    Ok(())
}

const PROTECTED: [&str; 7] = [
    "math",
    "string",
    "table",
    "type",
    "tonumber",
    "ipairs",
    "setmetatable",
];

fn envobj(e: &Node, environments: &HashSet<usize>) -> bool {
    let e = unparen(e);
    let out = match &*e.k() {
        Kind::Name { name, var } => match var {
            None => &**name == "_G" || &**name == "_ENV",
            Some(v) => environments.contains(&vk(v)),
        },
        Kind::Call { func, .. } => match &*func.k() {
            Kind::Name { name, var } => {
                var.is_none()
                    && (&**name == "getfenv" || &**name == "getgenv" || &**name == "getrenv")
            }
            _ => false,
        },
        _ => false,
    };
    out
}

fn stable_intrinsics(body: &[Node]) -> bool {
    let mut aliases: HashSet<usize> = HashSet::new();
    let mut environments: HashSet<usize> = HashSet::new();
    for n in walk_block(body) {
        if let Some((v, expr)) = single_local(&n) {
            if envobj(&expr, &environments) {
                environments.insert(vk(&v));
            }
        }
    }
    for n in walk_block(body) {
        if let Some((v, expr)) = single_local(&n) {
            if let Kind::Name { name, var } = &*expr.k() {
                if var.is_none() && PROTECTED.contains(&&**name) {
                    aliases.insert(vk(&v));
                }
            }
        }
    }
    for n in walk_block(body) {
        if let Kind::Call { func, args } = &*n.k() {
            if let Kind::Name { name, var } = &*func.k() {
                if var.is_none()
                    && &**name == "rawset"
                    && args.len() >= 2
                    && envobj(&args[0], &environments)
                {
                    if literal_in_protected(&args[1], &PROTECTED) || literal_val(&args[1]).is_none()
                    {
                        return false;
                    }
                }
            }
        }
        let targets: Vec<Node> = match &*n.k() {
            Kind::Assign { targets, .. } => (**targets).clone(),
            Kind::CompoundAssign { target, .. } => vec![target.clone()],
            Kind::FunctionStat { target, .. } => vec![target.clone()],
            _ => Vec::new(),
        };
        for target in targets {
            if let Kind::Name { name, var } = &*target.k() {
                if var.is_none() && PROTECTED.contains(&&**name) {
                    return false;
                }
            }
            if let Kind::Index { obj, key } = &*target.k() {
                if envobj(obj, &environments) {
                    if literal_in_protected(key, &PROTECTED) || literal_val(key).is_none() {
                        return false;
                    }
                }
                let mut root = obj.clone();
                loop {
                    let next = match &*root.k() {
                        Kind::Index {
                            obj: inner,
                            key: rkey,
                        } => {
                            let (io, rk) = (inner.clone(), rkey.clone());
                            if envobj(&io, &environments) {
                                if literal_in_protected(&rk, &PROTECTED)
                                    || literal_val(&rk).is_none()
                                {
                                    return false;
                                }
                            }
                            Some(io)
                        }
                        _ => None,
                    };
                    match next {
                        Some(io) => root = io,
                        None => break,
                    }
                }
                let root_kind = &*root.k();
                if let Kind::Name { name, var } = root_kind {
                    let bad = match var {
                        None => PROTECTED.contains(&&**name),
                        Some(v) => aliases.contains(&vk(v)),
                    };
                    if bad {
                        return false;
                    }
                }
            }
        }
    }
    true
}

fn candidate(body: &[Node]) -> bool {
    for n in walk_block(body) {
        if let Some((_, expr)) = single_local(&n) {
            if let Kind::Table(fields) = &*expr.k() {
                if fields.len() >= 2
                    && fields.iter().all(|Field(k, _, v)| {
                        *k == FieldKind::Pos && matches!(&*v.k(), Kind::Str(_))
                    })
                {
                    return true;
                }
            }
        }
        if let Kind::LocalFunction(l) = &*n.k() {
            if let Some((_, pvars, body)) = func_parts(&l.func) {
                if let Some(pvars) = pvars {
                    if pvars.len() == 2 && !body.is_empty() {
                        if let Kind::If(st) = &*body[0].k() {
                            if st.tests.len() == 1 {
                                if let Kind::Index { key, .. } = &*st.tests[0].k() {
                                    if var_of(key).map(|v| var_eq(&v, &pvars[1])) == Some(true) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

#[derive(Default)]
struct Stats {
    pools: usize,
    pool_entries: usize,
    pool_reads: usize,
    ciphers: usize,
    cipher_calls: usize,
    cipher_strings: usize,
}

fn decode_work(work: &mut Vec<Node>, stats: &mut Stats) -> SResult<()> {
    let blocks = collect_lists(work);
    for bref in &blocks {
        let len = bref.len_of(work);
        for i in 0..len {
            let found = bref.with(work, |b| find_pool(b, i))?;
            let mut pool = match found {
                Some(p) => p,
                None => continue,
            };
            pool_ownership(work, &mut pool)?;
            let mut rw = Rewrite::new(Some(pool.clone()), None);
            rw.written = assigned(work).iter().map(|v| vk(v)).collect();
            let mut env = EnvMap::new();
            rw.block(work, &mut env)?;
            let ids: HashSet<u64> = pool.nodes.iter().map(|s| s.id).collect();
            let private: HashSet<Option<usize>> = [Some(vk(&pool.var)), Some(vk(&pool.accessor))]
                .into_iter()
                .collect();
            if escape_after_removal(work, &ids, &private) {
                return Err(Flow::Unknown);
            }
            remove_ids(work, &ids);
            stats.pools += 1;
            match env_get(&pool.value, &pool.var)? {
                Value::Table(t) => stats.pool_entries += t.borrow().length() as usize,
                _ => return Err(Flow::Unknown),
            }
            stats.pool_reads += rw.replacements;
            break;
        }
    }

    let blocks = collect_lists(work);
    for bref in &blocks {
        let found = bref.with(work, |b| find_cipher(b));
        let dec = match found {
            Some(d) => Rc::new(RefCell::new(d)),
            None => continue,
        };
        let (decvar, gettervar) = {
            let d = dec.borrow();
            (d.var.clone(), d.getter.clone())
        };
        let mut env = EnvMap::new();
        env.set(&decvar, Value::Decoder(dec.clone()));
        env.set(
            &gettervar,
            Value::Getter(Rc::new(Getter {
                decoder: dec.clone(),
            })),
        );
        drop_cache_saves(work, &gettervar);
        let mut rw = Rewrite::new(None, Some(dec.clone()));
        rw.written = assigned(work).iter().map(|v| vk(v)).collect();
        rw.block(work, &mut env)?;
        let ids: HashSet<u64> = dec.borrow().scaffolding.iter().map(|s| s.id).collect();
        remove_ids(work, &ids);
        let private = dec.borrow().private.clone();
        dead_aliases(work, &private);
        if escape_after_removal(work, &HashSet::new(), &private) {
            return Err(Flow::Unknown);
        }
        stats.ciphers += 1;
        stats.cipher_calls += rw.calls;
        stats.cipher_strings += dec.borrow().values.len();
    }

    if stats.pools == 0 && stats.ciphers == 0 {
        return Err(Flow::Unknown);
    }
    Ok(())
}

pub fn decode_strings(body: &mut Vec<Node>, log: Option<&mut DecodeLog>) -> bool {
    if !candidate(body) || !stable_intrinsics(body) {
        return false;
    }
    let mut work: Vec<Node> = body.iter().map(fresh_copy).collect();
    let mut stats = Stats::default();
    if decode_work(&mut work, &mut stats).is_err() {
        return false;
    }
    *body = work;
    if let Some(log) = log {
        log.pools = stats.pools;
        log.pool_entries = stats.pool_entries;
        log.pool_reads = stats.pool_reads;
        log.ciphers = stats.ciphers;
        log.cipher_calls = stats.cipher_calls;
        log.cipher_strings = stats.cipher_strings;
    }
    true
}

// LeakD deobfuscator - leakd.fr
