// By LeakD - leakd.fr

use std::cell::RefCell;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::common::py::{Int128, Num, PyStr};
use crate::ir::var::Var;
use crate::syntax::ast::Node;

#[derive(Clone)]
pub enum PyKey {
    Nil,
    Int(i128),
    Float(u64),
    Str(PyStr),
    Obj(std::rc::Rc<Value>),
}

impl PyKey {
    pub fn from_value(v: &Value) -> PyKey {
        match v {
            Value::Nil => PyKey::Nil,
            Value::Bool(b) => PyKey::Int(if *b { 1 } else { 0 }),
            Value::Num(Num::Int(i)) => PyKey::Int((*i).to_i128()),
            Value::Num(Num::Float(f)) => {
                if f.is_finite() && f.fract() == 0.0 && *f >= -1.7e38 && *f <= 1.7e38 {
                    PyKey::Int(*f as i128)
                } else {
                    PyKey::Float(f.to_bits())
                }
            }
            Value::Str(s) => PyKey::Str(s.clone()),
            _ => PyKey::Obj(std::rc::Rc::new(v.clone())),
        }
    }
}

fn obj_id(v: &Value) -> u64 {
    match v {
        Value::Table(t) => Rc::as_ptr(t) as *const u8 as u64,
        Value::Func(f) => Rc::as_ptr(f) as *const u8 as u64,
        Value::Closure(c) => Rc::as_ptr(c) as *const u8 as u64,
        Value::Sym(s) => Rc::as_ptr(s) as *const u8 as u64,
        Value::SymMulti(s) => Rc::as_ptr(s) as *const u8 as u64,
        Value::Lin(l) => Rc::as_ptr(l) as *const u8 as u64,
        Value::VarBox(b) => Rc::as_ptr(b) as *const u8 as u64,
        Value::RegFile(r) => Rc::as_ptr(r) as *const u8 as u64,
        _ => 0,
    }
}

impl PartialEq for PyKey {
    fn eq(&self, other: &PyKey) -> bool {
        match (self, other) {
            (PyKey::Nil, PyKey::Nil) => true,
            (PyKey::Int(a), PyKey::Int(b)) => a == b,
            (PyKey::Float(a), PyKey::Float(b)) => a == b,
            (PyKey::Str(a), PyKey::Str(b)) => a == b,
            (PyKey::Obj(a), PyKey::Obj(b)) => obj_id(a) == obj_id(b),
            _ => false,
        }
    }
}

impl Eq for PyKey {}

impl Hash for PyKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            PyKey::Nil => 0u8.hash(state),
            PyKey::Int(i) => {
                1u8.hash(state);
                i.hash(state);
            }
            PyKey::Float(bits) => {
                2u8.hash(state);
                bits.hash(state);
            }
            PyKey::Str(s) => {
                3u8.hash(state);
                s.hash(state);
            }
            PyKey::Obj(v) => {
                4u8.hash(state);
                obj_id(v).hash(state);
            }
        }
    }
}

pub struct PyDict<K, V> {
    index: crate::common::py::FxHashMap<K, u32>,
    entries: Vec<Option<(K, V)>>,
    live: usize,
}

impl<K, V> Default for PyDict<K, V> {
    fn default() -> Self {
        PyDict {
            index: crate::common::py::FxHashMap::default(),
            entries: Vec::new(),
            live: 0,
        }
    }
}

impl<K: Clone + Eq + Hash, V> PyDict<K, V> {
    pub fn new() -> PyDict<K, V> {
        PyDict::default()
    }

    pub fn len(&self) -> usize {
        self.live
    }

    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    pub fn get(&self, k: &K) -> Option<&V> {
        self.index
            .get(k)
            .and_then(|i| self.entries[*i as usize].as_ref())
            .map(|(_, v)| v)
    }

    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        let i = *self.index.get(k)? as usize;
        self.entries[i].as_mut().map(|(_, v)| v)
    }

    pub fn contains(&self, k: &K) -> bool {
        self.index.contains_key(k)
    }

    pub fn set(&mut self, k: K, v: V) {
        if let Some(&i) = self.index.get(&k) {
            if let Some(slot) = self.entries[i as usize].as_mut() {
                slot.1 = v;
                return;
            }
        }
        let i = self.entries.len();
        self.entries.push(Some((k.clone(), v)));
        self.index.insert(k, i as u32);
        self.live += 1;
    }

    pub fn remove(&mut self, k: &K) -> Option<V> {
        let i = self.index.remove(k)? as usize;
        self.entries[i].take().map(|(_, v)| {
            self.live -= 1;
            v
        })
    }

    pub fn items(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries
            .iter()
            .filter_map(|e| e.as_ref().map(|(k, v)| (k, v)))
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.items().map(|(_, v)| v)
    }
}

impl<K: Clone + Eq + Hash, V: Clone> Clone for PyDict<K, V> {
    fn clone(&self) -> PyDict<K, V> {
        PyDict {
            index: self.index.clone(),
            entries: self.entries.clone(),
            live: self.live,
        }
    }
}

impl<K: Clone + Eq + Hash, V: Clone> PyDict<K, V> {
    pub fn clone_dict(&self) -> PyDict<K, V> {
        self.clone()
    }
}

pub enum HStore {
    Dense(Box<DenseStore>),
    Dict(Box<PyDict<PyKey, Value>>),
}

#[derive(Clone)]
pub struct DenseStore {
    vals: Vec<Value>,
    count: usize,
    extra: Option<Box<DenseExtra>>,
}

#[derive(Clone)]
struct DenseExtra {
    bits: Vec<u64>,
    order: Vec<u32>,
    others: Vec<Option<(PyKey, Value)>>,
}

const ORDER_OTHER: u32 = 0x8000_0000;
const ORDER_TOMB: u32 = 0xFFFF_FFFF;
const DENSE_MAX_KEY: i128 = 262_144;

#[inline]
fn dense_bit(bits: &[u64], i: usize) -> bool {
    bits.get(i >> 6)
        .map_or(false, |w| w & (1u64 << (i & 63)) != 0)
}

#[inline]
fn dense_slot(k: &PyKey, len: usize) -> Option<usize> {
    if let PyKey::Int(i) = k {
        if *i >= 1 && *i <= len as i128 {
            return Some((*i - 1) as usize);
        }
    }
    None
}

#[inline]
fn other_index(others: &[Option<(PyKey, Value)>], k: &PyKey) -> Option<usize> {
    others
        .iter()
        .position(|e| e.as_ref().map(|(kk, _)| kk == k).unwrap_or(false))
}

impl Default for HStore {
    fn default() -> HStore {
        HStore::Dict(Box::new(PyDict::new()))
    }
}

impl DenseStore {
    fn new() -> DenseStore {
        DenseStore {
            vals: Vec::new(),
            count: 0,
            extra: None,
        }
    }

    fn ensure_extra(&mut self) {
        if self.extra.is_none() {
            let n = self.vals.len();
            let mut bits = vec![0u64; (n + 63) / 64];
            for i in 0..n {
                bits[i >> 6] |= 1u64 << (i & 63);
            }
            self.extra = Some(Box::new(DenseExtra {
                bits,
                order: (0..n as u32).collect(),
                others: Vec::new(),
            }));
        }
    }

    fn get(&self, k: &PyKey) -> Option<&Value> {
        match self.extra.as_deref() {
            None => match k {
                PyKey::Int(i) if *i >= 1 && *i <= self.vals.len() as i128 => {
                    Some(&self.vals[(*i - 1) as usize])
                }
                _ => None,
            },
            Some(x) => {
                if let Some(i) = dense_slot(k, self.vals.len()) {
                    if dense_bit(&x.bits, i) {
                        return Some(&self.vals[i]);
                    }
                }
                other_index(&x.others, k).and_then(|j| x.others[j].as_ref().map(|(_, v)| v))
            }
        }
    }

    fn contains(&self, k: &PyKey) -> bool {
        match self.extra.as_deref() {
            None => matches!(k, PyKey::Int(i) if *i >= 1 && *i <= self.vals.len() as i128),
            Some(x) => {
                if let Some(i) = dense_slot(k, self.vals.len()) {
                    if dense_bit(&x.bits, i) {
                        return true;
                    }
                }
                other_index(&x.others, k).is_some()
            }
        }
    }

    fn set(&mut self, k: PyKey, v: Value) {
        if self.extra.is_none() {
            if let PyKey::Int(i) = k {
                if i >= 1 && i <= DENSE_MAX_KEY {
                    let pos = (i - 1) as usize;
                    if pos <= self.vals.len() {
                        if pos == self.vals.len() {
                            self.vals.push(v);
                            self.count += 1;
                        } else {
                            self.vals[pos] = v;
                        }
                        return;
                    }
                }
            }
            self.ensure_extra();
        }
        let DenseStore { vals, count, extra } = self;
        let x = extra.as_mut().unwrap();
        if let Some(j) = other_index(&x.others, &k) {
            if let Some(slot) = x.others[j].as_mut() {
                slot.1 = v;
            }
            return;
        }
        if let PyKey::Int(i) = k {
            if i >= 1 && i <= DENSE_MAX_KEY {
                let pos = (i - 1) as usize;
                if pos <= vals.len() + 64 {
                    if pos >= vals.len() {
                        vals.resize(pos + 1, Value::Nil);
                    }
                    let words = (pos + 1 + 63) / 64;
                    if words > x.bits.len() {
                        x.bits.resize(words, 0);
                    }
                    if !dense_bit(&x.bits, pos) {
                        x.bits[pos >> 6] |= 1u64 << (pos & 63);
                        *count += 1;
                        x.order.push(pos as u32);
                    }
                    vals[pos] = v;
                    return;
                }
            }
        }
        let idx = x.others.len();
        x.others.push(Some((k, v)));
        *count += 1;
        x.order.push(ORDER_OTHER | idx as u32);
    }

    fn remove(&mut self, k: &PyKey) -> Option<Value> {
        if self.extra.is_none() {
            let present = matches!(k, PyKey::Int(i) if *i >= 1 && *i <= self.vals.len() as i128);
            if !present {
                return None;
            }
            self.ensure_extra();
        }
        let DenseStore { vals, count, extra } = self;
        let x = extra.as_mut().unwrap();
        if let Some(i) = dense_slot(k, vals.len()) {
            if dense_bit(&x.bits, i) {
                x.bits[i >> 6] &= !(1u64 << (i & 63));
                *count -= 1;
                if let Some(slot) = x.order.iter_mut().find(|c| **c == i as u32) {
                    *slot = ORDER_TOMB;
                }
                return Some(std::mem::replace(&mut vals[i], Value::Nil));
            }
        }
        if let Some(j) = other_index(&x.others, k) {
            let code = ORDER_OTHER | j as u32;
            if let Some(slot) = x.order.iter_mut().find(|c| **c == code) {
                *slot = ORDER_TOMB;
            }
            *count -= 1;
            return x.others[j].take().map(|(_, v)| v);
        }
        None
    }

    fn items(&self) -> Vec<(PyKey, Value)> {
        match self.extra.as_deref() {
            None => self
                .vals
                .iter()
                .enumerate()
                .map(|(i, v)| (PyKey::Int(i as i128 + 1), v.clone()))
                .collect(),
            Some(x) => {
                let mut out = Vec::with_capacity(x.order.len());
                for code in &x.order {
                    if *code == ORDER_TOMB {
                        continue;
                    }
                    if *code & ORDER_OTHER != 0 {
                        if let Some(Some((k, v))) = x.others.get((*code & !ORDER_OTHER) as usize) {
                            out.push((k.clone(), v.clone()));
                        }
                    } else {
                        let i = *code as usize;
                        if dense_bit(&x.bits, i) {
                            out.push((PyKey::Int(i as i128 + 1), self.vals[i].clone()));
                        }
                    }
                }
                out
            }
        }
    }
}

// Coded by prostone

impl HStore {
    pub fn new() -> HStore {
        HStore::default()
    }

    pub fn get(&self, k: &PyKey) -> Option<&Value> {
        match self {
            HStore::Dense(d) => d.get(k),
            HStore::Dict(d) => d.get(k),
        }
    }

    pub fn contains(&self, k: &PyKey) -> bool {
        match self {
            HStore::Dense(d) => d.contains(k),
            HStore::Dict(d) => d.contains(k),
        }
    }

    fn into_dense(&mut self) {
        if let HStore::Dict(d) = self {
            if d.is_empty() {
                *self = HStore::Dense(Box::new(DenseStore::new()));
                return;
            }
            let items: Vec<(PyKey, Value)> =
                d.items().map(|(k, v)| (k.clone(), v.clone())).collect();
            let mut h = DenseStore::new();
            for (k, v) in items {
                h.set(k, v);
            }
            *self = HStore::Dense(Box::new(h));
        }
    }

    pub fn set(&mut self, k: PyKey, v: Value) {
        if let HStore::Dict(_) = self {
            let int_key = matches!(&k, PyKey::Int(i) if *i >= 1 && *i <= DENSE_MAX_KEY);
            if int_key {
                self.into_dense();
            }
        }
        match self {
            HStore::Dense(d) => d.set(k, v),
            HStore::Dict(d) => d.set(k, v),
        }
    }

    pub fn remove(&mut self, k: &PyKey) -> Option<Value> {
        match self {
            HStore::Dense(d) => d.remove(k),
            HStore::Dict(d) => d.remove(k),
        }
    }

    pub fn len(&self) -> usize {
        match self {
            HStore::Dense(d) => d.count,
            HStore::Dict(d) => d.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn items(&self) -> Vec<(PyKey, Value)> {
        match self {
            HStore::Dense(d) => d.items(),
            HStore::Dict(d) => d.items().map(|(k, v)| (k.clone(), v.clone())).collect(),
        }
    }

    pub fn values(&self) -> Vec<Value> {
        self.items().into_iter().map(|(_, v)| v).collect()
    }

    pub fn keys(&self) -> Vec<PyKey> {
        self.items().into_iter().map(|(k, _)| k).collect()
    }

    pub fn clear(&mut self) {
        *self = HStore::Dict(Box::new(PyDict::new()));
    }
}

impl Clone for HStore {
    fn clone(&self) -> HStore {
        match self {
            HStore::Dense(d) => HStore::Dense(Box::new((**d).clone())),
            HStore::Dict(d) => HStore::Dict(Box::new((**d).clone())),
        }
    }
}

pub const BORN_NONE: u64 = u64::MAX;

pub fn track_rc(rc: &Rc<RefCell<HTable>>) {
    HT_REGISTRY.with(|r| {
        let mut list = r.borrow_mut();
        list.push(Rc::downgrade(rc));
        if list.len() >= 4_096 && list.len().is_power_of_two() {
            list.retain(|w| w.strong_count() > 0);
        }
    });
}

pub fn track_table(v: Value) -> Value {
    if let Value::Table(rc) = &v {
        track_rc(rc);
    }
    v
}

thread_local! {
    static HT_REGISTRY: std::cell::RefCell<Vec<std::rc::Weak<std::cell::RefCell<HTable>>>> =
        std::cell::RefCell::new(Vec::new());
}

pub fn clear_registered_tables() {
    HT_REGISTRY.with(|r| {
        let mut list = r.borrow_mut();
        for w in list.drain(..) {
            if let Some(rc) = w.upgrade() {
                if let Ok(mut t) = rc.try_borrow_mut() {
                    let had = !t.hash.is_empty()
                        || t.meta.is_some()
                        || t.multi_tail.is_some()
                        || t.escaped.is_some();
                    if had {
                        t.hash.clear();
                        t.meta = None;
                        t.multi_tail = None;
                        t.escaped = None;
                    }
                }
            }
        }
    });
}

pub struct HTable {
    pub id: Option<u64>,
    pub hash: HStore,
    pub tag: Option<Rc<str>>,
    pub meta: Option<Rc<Value>>,
    pub multi_tail: Option<Rc<(i64, Rc<SymMulti>)>>,
    pub escaped: Option<Node>,
    pub fresh: bool,
    pub born: u64,
}

impl HTable {
    pub fn new(id: Option<u64>, tag: Option<String>) -> HTable {
        HTable {
            id,
            hash: HStore::new(),
            tag: tag.map(|t| Rc::from(t.as_str())),
            meta: None,
            multi_tail: None,
            escaped: None,
            fresh: false,
            born: BORN_NONE,
        }
    }

    pub fn new_rc(id: Option<u64>, tag: Option<String>) -> Rc<RefCell<HTable>> {
        let rc = Rc::new(RefCell::new(HTable::new(id, tag)));
        track_rc(&rc);
        rc
    }
}

pub struct HFunc {
    pub id: i64,
    pub kind: String,
    pub elem: Option<i64>,
    pub boxes: Option<Value>,
    pub obj: Option<Value>,
    pub name: Option<String>,
}

pub struct LClosure {
    pub func: Node,
    pub env: PyDict<u64, Cell>,
    pub varargs: Option<Value>,
    pub tag: Option<String>,
}

pub type Cell = Rc<RefCell<Value>>;

pub fn cell(v: Value) -> Cell {
    Rc::new(RefCell::new(v))
}

pub fn cell_get(c: &Cell) -> Value {
    c.borrow().clone()
}

pub fn cell_set(c: &Cell, v: Value) {
    *c.borrow_mut() = v;
}

pub struct Sym {
    pub e: Node,
    pub size: usize,
}

pub struct SymMulti {
    pub var: Var,
    pub offset: i64,
}

#[derive(Clone)]
pub struct Lin {
    pub c: i64,
    pub terms: PyDict<u64, (Rc<SymMulti>, i64)>,
}

pub struct VarBox {
    pub var: Var,
}

#[derive(Clone)]
pub enum Value {
    Nil,
    Bool(bool),
    Num(Num),
    Str(PyStr),
    Table(Rc<RefCell<HTable>>),
    Func(Rc<RefCell<HFunc>>),
    Closure(Rc<LClosure>),
    Sym(Rc<Sym>),
    SymMulti(Rc<SymMulti>),
    Lin(Rc<Lin>),
    VarBox(Rc<RefCell<VarBox>>),
    RegFile(Rc<RefCell<crate::vm::engine::RegFile>>),
    ClosureHint(std::rc::Rc<crate::syntax::ast::Key>),
    Opaque(Rc<str>),
}

impl Value {
    pub fn int(i: i128) -> Value {
        Value::Num(Num::Int(Int128::from_i128(i)))
    }
    #[allow(non_snake_case)]
    pub fn Float(f: f64) -> Value {
        Value::Num(Num::Float(f))
    }
    pub fn string(s: &str) -> Value {
        Value::Str(Rc::from(s))
    }
    pub fn table(t: HTable) -> Value {
        let rc = Rc::new(RefCell::new(t));
        track_rc(&rc);
        Value::Table(rc)
    }
    pub fn is_nil(&self) -> bool {
        matches!(self, Value::Nil)
    }
    pub fn as_num(&self) -> Option<Num> {
        match self {
            Value::Num(n) => Some(*n),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn truthy(&self) -> bool {
        !matches!(self, Value::Nil | Value::Bool(false))
    }

    pub fn get_str(&self, name: &str) -> Option<Value> {
        match self {
            Value::Table(t) => match t.borrow().hash.get(&PyKey::Str(Rc::from(name))) {
                Some(v) if !v.is_nil() => Some(v.clone()),
                _ => None,
            },
            _ => None,
        }
    }
}

pub fn same_obj(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Table(x), Value::Table(y)) => Rc::ptr_eq(x, y),
        (Value::Func(x), Value::Func(y)) => Rc::ptr_eq(x, y),
        (Value::Closure(x), Value::Closure(y)) => Rc::ptr_eq(x, y),
        (Value::Sym(x), Value::Sym(y)) => Rc::ptr_eq(x, y),
        (Value::SymMulti(x), Value::SymMulti(y)) => Rc::ptr_eq(x, y),
        (Value::Lin(x), Value::Lin(y)) => Rc::ptr_eq(x, y),
        (Value::VarBox(x), Value::VarBox(y)) => Rc::ptr_eq(x, y),
        (Value::RegFile(x), Value::RegFile(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

pub fn display(v: &Value) -> String {
    match v {
        Value::Nil => "nil".to_string(),
        Value::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        Value::Num(n) => n.py_repr(),
        Value::Str(s) => format!("{:?}", s),
        Value::Table(t) => {
            let t = t.borrow();
            format!("<HT{}>", t.id.map(|i| i.to_string()).unwrap_or_default())
        }
        Value::Func(f) => {
            let f = f.borrow();
            if f.kind == "builtin" {
                format!("<builtin {}>", f.name.clone().unwrap_or_default())
            } else {
                format!("<HF{} {} {:?}>", f.id, f.kind, f.elem)
            }
        }
        Value::Closure(_) => "<LClosure>".to_string(),
        Value::Sym(s) => format!("Sym({})", crate::syntax::ast::expr_to_source(&s.e)),
        Value::SymMulti(m) => format!(
            "SymMulti({}+{})",
            crate::ir::var::var_name(&m.var),
            m.offset
        ),
        Value::Lin(l) => format!("Lin({})", l.c),
        Value::VarBox(b) => format!("VarBox({})", crate::ir::var::var_name(&b.borrow().var)),
        Value::RegFile(_) => "<RegFile>".to_string(),
        Value::Opaque(t) => format!("<opaque {}>", t),
        Value::ClosureHint(k) => format!("<closurehint {:?}>", k),
    }
}

pub fn lua_type_name(v: &Value) -> Option<&'static str> {
    match v {
        Value::Nil => Some("nil"),
        Value::Bool(_) => Some("boolean"),
        Value::Num(_) => Some("number"),
        Value::Str(_) => Some("string"),
        Value::Table(_) | Value::RegFile(_) => Some("table"),
        Value::Func(_) | Value::Closure(_) => Some("function"),
        _ => None,
    }
}

// Made by LeakD
