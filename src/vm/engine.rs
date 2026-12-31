// prostone @ leakd.fr

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::cfg::{Block, CFG};
use crate::ir::var::{irvar, v, var_id, var_name, FrameRef, Var};
use crate::loading::loader::Sample;
use crate::syntax::ast::*;
use crate::vm::luaeval::truthy;
use crate::vm::value::*;
use crate::vm::vmdump::{is_new_vm, Objs, Roots};

pub type BuiltinFn = crate::vm::builtins_lua::BuiltinFn;

pub enum IrItem {
    Stat(Node),
    Branch(Node, bool),
    Snap(Option<Node>),
}

#[derive(Clone)]
pub enum WriteVal {
    Val(Value),
    NonConst,
}

#[derive(Clone)]
pub enum WriteEntry {
    Reg(i64, WriteVal),
    Multi(i64),
}

pub struct ReadState {
    pub snap: usize,
    pub nodes: Vec<Node>,
    pub temp: Var,
}

pub struct RegFile {
    pub frame: Option<FrameRef>,
    pub prefix: String,
    pub vars: HashMap<i64, Var>,
    pub cur: HashMap<i64, Value>,
    pub multi: Option<(i64, Rc<SymMulti>)>,
    pub known: HashMap<i64, Value>,
    pub use_hints: bool,
    pub written: Vec<WriteEntry>,
    pub multi_created: HashMap<u64, i64>,
    pub reads: HashMap<i64, ReadState>,
    pub consumed: bool,
}

impl RegFile {
    pub fn new() -> RegFile {
        RegFile {
            frame: None,
            prefix: String::new(),
            vars: HashMap::new(),
            cur: HashMap::new(),
            multi: None,
            known: HashMap::new(),
            use_hints: false,
            written: Vec::new(),
            multi_created: HashMap::new(),
            reads: HashMap::new(),
            consumed: false,
        }
    }

    pub fn reset(&mut self) {
        self.cur.clear();
        self.written.clear();
        self.multi_created.clear();
        self.reads.clear();
        self.consumed = false;
    }

    pub fn var(&mut self, k: i64) -> Var {
        if let Some(v) = self.vars.get(&k) {
            return v.clone();
        }
        let name = format!("{}R{}", self.prefix, k);
        let v = irvar(&name, "reg", self.frame.clone(), Some(k));
        self.vars.insert(k, v.clone());
        v
    }
}

pub struct FrameData {
    pub n: u64,
    pub prefix: String,
    pub closure: Value,
    pub regs: Rc<RefCell<RegFile>>,
    pub args_var: Var,
    pub ctx: Value,
    pub loop_args: Vec<Value>,
    pub entry_ir: Vec<Node>,
    pub cfg: Option<CFG>,
    pub numparams: usize,
    pub uses_varargs: bool,
    pub unit_temp_pools: HashMap<i64, Vec<Var>>,
    pub new_vm: bool,
    pub regs_pos: i64,
    pub encrypted: bool,
    pub hints: Rc<RefCell<HashMap<u64, HashMap<i64, Value>>>>,
    pub node_for_ctx: Option<Rc<RefCell<crate::vm::enginelift::LiftCtx>>>,
}

pub struct Protocol {
    pub args1: Vec<Value>,
    pub inst_pos: usize,
    pub ilist: Value,
    pub opfield: PyKey,
    pub ilist_key: PyKey,
    pub ctx_pos_loop: usize,
    pub hparam_loop: HashMap<usize, usize>,
    pub ret_done: i64,
    pub ret_base: i64,
    pub ret_count: i64,
    pub ret_pc: i64,
    pub ret_top: i64,
    pub pc_pos: usize,
    pub top_pos: usize,
    pub fetch_off: i64,
    pub pc_arg_off: i64,
    pub init_top: Value,
    pub init_fetch: i64,
    pub exit_fn: Option<Value>,
}

pub struct FuncInfo {
    pub func: Node,
    pub cfg: Option<Rc<CFG>>,
    pub body: Rc<Vec<Node>>,
    pub simple_env: bool,
    pub raw_locals: bool,
    pub no_nested: bool,
    pub calls: usize,
}

#[derive(Clone)]
pub struct Env {
    pub vars: PyDict<u64, Cell>,
    pub varargs: Vec<Value>,
}

impl Env {
    pub fn new() -> Env {
        Env {
            vars: PyDict::new(),
            varargs: Vec::new(),
        }
    }
}

pub enum HookRet {
    Val(Value),
    NoHook,
}

pub type JournalEntry = (Rc<RefCell<HTable>>, PyKey, Option<Value>);

#[derive(Clone)]
pub enum NativeFn {
    Unpack { k1: i128, start: i128, k2: i128 },
    TableUnpack,
    StoreValues,
    CallClosure(Value),
}

pub struct DiscoverState {
    pub rec_ncalls: usize,
    pub rec_args1: Vec<Value>,
    pub rec_args2: Vec<Value>,
    pub rec_exitcall: Option<(Value, Vec<Value>)>,
    pub fetch_key: Option<Node>,
    pub inst1: Option<Value>,
    pub htable: Option<Value>,
    pub opkey: Option<Value>,
    pub opfield: Option<Value>,
    pub ilist: Option<Value>,
    pub fetch1: Option<Value>,
    pub hist: Vec<(Value, Value, Value)>,
    pub probes: Vec<Var>,
    pub handler_ids: HashSet<u64>,
}

impl DiscoverState {
    pub fn new(handler_ids: HashSet<u64>) -> DiscoverState {
        DiscoverState {
            rec_ncalls: 0,
            rec_args1: Vec::new(),
            rec_args2: Vec::new(),
            rec_exitcall: None,
            fetch_key: None,
            inst1: None,
            htable: None,
            opkey: None,
            opfield: None,
            ilist: None,
            fetch1: None,
            hist: Vec::new(),
            probes: (1..=8)
                .map(|i| irvar(&format!("__P{}", i), "probe", None, None))
                .collect(),
            handler_ids,
        }
    }
}

pub struct Engine {
    pub sample: Sample,
    pub roots: Roots,
    pub objs: Objs,
    pub obj: Value,
    pub new_vm: bool,

    pub finfo: HashMap<u64, FuncInfo>,
    pub unpack_cache: HashMap<u64, Option<NativeFn>>,
    pub native_cache: HashMap<u64, Option<NativeFn>>,
    pub ir: Vec<IrItem>,
    pub decisions: Vec<bool>,
    pub dpos: usize,
    pub new_points: Vec<usize>,
    pub journal: Option<Vec<JournalEntry>>,
    pub gen: u64,
    pub temp_counter: usize,
    pub temp_pool: Vec<Var>,
    pub steps: usize,
    pub max_steps: usize,
    pub max_ir: usize,
    pub type_syms: Option<HashMap<u64, Value>>,
    pub type_guesses: Option<Vec<String>>,
    pub type_calls: usize,
    pub current_frame: Option<FrameRef>,
    pub desc_info: HashMap<u64, (Rc<RefCell<RegFile>>, i64)>,
    pub desc_keep: Vec<Value>,
    pub rf_tables: HashSet<u64>,
    pub mat_busy: HashSet<u64>,
    pub builtins: HashMap<String, BuiltinFn>,
    pub globals: Value,
    pub string_meta: Value,
    pub lib_names: HashMap<u64, String>,
    pub coproc: Option<crate::vm::runtime::LuauCoproc>,
    pub delegate: HashMap<u64, String>,
    pub protect_obj: bool,
    pub objfield_names: HashMap<u64, PyKey>,
    pub elem_of: HashMap<u64, i64>,

    pub htable: Option<Value>,
    pub loop_fn: Value,
    pub handler_ids: HashSet<u64>,
    pub loop_args0: Value,
    pub wrapper_fn: Option<Value>,
    pub wrapper_elem: Option<i64>,
    pub loop_elem: i64,
    pub closure_objs: HashMap<u64, Value>,
    pub native_objs: HashMap<u64, (Value, i64)>,
    pub cff_objs: HashMap<u64, (Value, i64)>,
    pub closure_parent: HashMap<u64, Option<FrameRef>>,
    pub frame_of: HashMap<u64, FrameRef>,
    pub frames: Vec<FrameRef>,
    pub pending: Vec<Value>,
    pub keyed_closures: Vec<u64>,
    pub dead_frames: Vec<FrameRef>,
    pub fox_keys: HashMap<(String, i64), HashMap<i64, Value>>,
    pub key_requests: Vec<(String, i64, Vec<i64>)>,
    pub standins: Vec<(FrameRef, Block, (i64, Value, Option<(i64, Rc<SymMulti>)>))>,
    pub keyed_unit: bool,
    pub protocol: Option<Protocol>,
    pub hints: Rc<RefCell<HashMap<u64, HashMap<i64, Value>>>>,
    pub constret: HashMap<Key, Option<Vec<Value>>>,
    pub decode_swept: HashSet<(u64, u64)>,
    pub inner_map: HashMap<u64, i64>,
    pub main_closure: Option<Value>,
    pub tempdefs: HashMap<u64, Node>,
    pub frame_counter: u64,

    pub call_hook_active: bool,
    pub index_hook_active: bool,
    pub closure_hook_active: bool,
    pub key_probe_active: bool,
    pub discover_state: Option<DiscoverState>,
    pub setup_captured: Option<Vec<Value>>,
    pub setup_active: bool,
    pub mono_state: Option<Box<dyn std::any::Any>>,
}

pub fn oid(v: &Value) -> u64 {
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

pub fn is_plain(v: &Value) -> bool {
    matches!(
        v,
        Value::Nil | Value::Bool(_) | Value::Num(_) | Value::Str(_)
    )
}

pub fn lua_type(v: &Value) -> Option<&'static str> {
    lua_type_name(v)
}

pub fn new_sym(e: Node) -> Value {
    Value::Sym(Rc::new(Sym { e, size: 1 }))
}

pub fn is_sym(v: &Value) -> bool {
    matches!(v, Value::Sym(_) | Value::SymMulti(_))
}

pub fn hget(t: &Rc<RefCell<HTable>>, k: &Value) -> Option<Value> {
    match t.borrow().hash.get(&PyKey::from_value(k)) {
        Some(v) if !v.is_nil() => Some(v.clone()),
        _ => None,
    }
}

pub fn table_len(t: &HTable) -> i64 {
    if t.hash.is_empty() {
        return 0;
    }
    let at = |k: i128| -> bool {
        match t.hash.get(&PyKey::Int(k)) {
            Some(v) => !v.is_nil(),
            None => false,
        }
    };
    let n = t.hash.len() as i128;
    if at(n) && !at(n + 1) {
        return n as i64;
    }
    let mut n = 0i128;
    while at(n + 1) {
        n += 1;
    }
    n as i64
}

pub fn first_value(vals: &[Value]) -> Value {
    match vals.first() {
        None => Value::Nil,
        Some(v) => v.clone(),
    }
}

pub fn expand_values(vals: &[Value], n: usize) -> Vec<Value> {
    if vals.len() == n && !vals.iter().any(|v| matches!(v, Value::SymMulti(_))) {
        return vals.to_vec();
    }
    if vals.len() > n {
        let head = &vals[..n];
        if !head.iter().any(|v| matches!(v, Value::SymMulti(_))) {
            return head.to_vec();
        }
    }
    let mut out: Vec<Value> = Vec::new();
    for v in vals {
        if out.len() >= n {
            break;
        }
        if let Value::SymMulti(m) = v {
            let mut off = m.offset;
            while out.len() < n {
                out.push(new_sym(SelectN(m.var.clone(), off + 1)));
                off += 1;
            }
            break;
        }
        out.push(v.clone());
    }
    while out.len() < n {
        out.push(Value::Nil);
    }
    out
}

pub fn multi_expr(m: &SymMulti) -> Node {
    if m.offset == 0 {
        MultiRef(m.var.clone())
    } else {
        Call(
            Name("select", None),
            vec![
                Number(Num::Int(Int128::from_i128(m.offset as i128 + 1))),
                MultiRef(m.var.clone()),
            ],
        )
    }
}

// By LeakD - leakd.fr

pub fn multi_tail_get(t: &HTable, k: &Value) -> Option<Value> {
    let mt = t.multi_tail.as_ref()?;
    let idx = mt.0;
    let m = &mt.1;
    let kn = match k {
        Value::Num(Num::Int(i)) => *i,
        Value::Num(Num::Float(f)) if f.fract() == 0.0 => Int128::from_i128(*f as i128),
        _ => return None,
    };
    if kn < idx as i128 {
        return None;
    }
    Some(new_sym(SelectN(
        m.var.clone(),
        m.offset + (kn - idx as i128).to_i128() as i64 + 1,
    )))
}

pub fn multi_len(t: &HTable) -> Value {
    let mt = t.multi_tail.as_ref().unwrap();
    new_sym(BinOp(
        "+",
        Number(Num::Int(Int128::from_i128(mt.0 as i128 - 1))),
        Call(Name("select", None), vec![String("#"), multi_expr(&mt.1)]),
    ))
}

pub fn builtin_expr(name: &str) -> Node {
    let parts: Vec<&str> = name.split('.').collect();
    let mut e = Name(parts[0], None);
    for p in &parts[1..] {
        e = Index(e, String(p));
    }
    e
}

pub fn raw_equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Num(x), Value::Num(y)) => {
            crate::vm::luaeval::lua_eq(&Value::Num(*x), &Value::Num(*y))
        }
        (Value::Table(_), Value::Table(_))
        | (Value::Func(_), Value::Func(_))
        | (Value::Closure(_), Value::Closure(_))
        | (Value::VarBox(_), Value::VarBox(_))
        | (Value::RegFile(_), Value::RegFile(_)) => same_obj(a, b),
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Nil, Value::Nil) => true,
        _ => false,
    }
}

pub fn lin_to_ir(l: &Lin) -> Node {
    let mut e: Option<Node> = None;
    for (_k, (m, co)) in l.terms.items() {
        let mut t = Call(Name("select", None), vec![String("#"), multi_expr(m)]);
        if *co != 1 {
            t = BinOp("*", Number(Num::Int(Int128::from_i128(*co as i128))), t);
        }
        e = Some(match e {
            None => t,
            Some(prev) => BinOp("+", prev, t),
        });
    }
    if l.c != 0 {
        e = Some(match e {
            Some(prev) => {
                if l.c > 0 {
                    BinOp("+", prev, Number(Num::Int(Int128::from_i128(l.c as i128))))
                } else {
                    BinOp(
                        "-",
                        prev,
                        Number(Num::Int(Int128::from_i128(-(l.c as i128)))),
                    )
                }
            }
            None => Number(Num::Int(Int128::from_i128(l.c as i128))),
        });
    }
    e.unwrap_or_else(|| Number(Num::Int(Int128::from_i128(0))))
}

pub fn lin_count(m: &Rc<SymMulti>) -> Lin {
    let base = Rc::new(SymMulti {
        var: m.var.clone(),
        offset: 0,
    });
    let mut terms = PyDict::new();
    terms.set(var_id(&m.var), (base, 1));
    Lin {
        c: -m.offset,
        terms,
    }
}

pub fn lin_add(a: &Lin, other: &Value, sign: i64) -> Value {
    match other {
        Value::Num(Num::Int(i)) => {
            let mut l = Lin {
                c: a.c + sign * ((*i).to_i128() as i64),
                terms: a.terms.clone_dict(),
            };
            lin_norm(&mut l)
        }
        Value::Lin(b) => {
            let mut terms = a.terms.clone_dict();
            for (k, (m, co)) in b.terms.items() {
                if let Some((oldm, oldco)) = terms.get(k).cloned() {
                    let nc = oldco + sign * co;
                    if nc == 0 {
                        terms.remove(k);
                    } else {
                        terms.set(*k, (oldm, nc));
                    }
                } else {
                    terms.set(*k, (m.clone(), sign * co));
                }
            }
            let mut l = Lin {
                c: a.c + sign * b.c,
                terms,
            };
            lin_norm(&mut l)
        }
        _ => Value::Nil,
    }
}

pub fn lin_neg(a: &Lin) -> Lin {
    let mut terms = PyDict::new();
    for (k, (m, co)) in a.terms.items() {
        terms.set(*k, (m.clone(), -co));
    }
    Lin { c: -a.c, terms }
}

pub fn lin_norm(l: &mut Lin) -> Value {
    if l.terms.is_empty() {
        return Value::Num(Num::Int(Int128::from_i128(l.c as i128)));
    }
    Value::Lin(Rc::new(Lin {
        c: l.c,
        terms: l.terms.clone_dict(),
    }))
}

pub fn lin_binop(op: &str, a: &Value, b: &Value) -> Option<Value> {
    if op == "+" {
        return match a {
            Value::Lin(l) => Some(lin_add(l, b, 1)),
            _ => match b {
                Value::Lin(l) => Some(lin_add(l, a, 1)),
                _ => None,
            },
        };
    }
    if op == "-" {
        return match a {
            Value::Lin(l) => Some(lin_add(l, b, -1)),
            _ => match b {
                Value::Lin(l) => {
                    let nb = lin_neg(l);
                    Some(lin_add(&nb, a, 1))
                }
                _ => None,
            },
        };
    }
    if matches!(op, "==" | "~=" | "<" | "<=" | ">" | ">=") {
        let d = match a {
            Value::Lin(l) => lin_add(l, b, -1),
            _ => match b {
                Value::Lin(l) => {
                    let nb = lin_neg(l);
                    lin_add(&nb, a, 1)
                }
                _ => return None,
            },
        };
        if let Value::Num(Num::Int(i)) = d {
            let r = match op {
                "==" => i == 0,
                "~=" => i != 0,
                "<" => i < 0,
                "<=" => i <= 0,
                ">" => i > 0,
                ">=" => i >= 0,
                _ => unreachable!(),
            };
            return Some(Value::Bool(r));
        }
    }
    None
}

impl Engine {
    pub fn new(sample: Sample, mut roots: Roots, objs: Objs) -> Res<Engine> {
        let obj = roots.obj.clone();
        let new_vm = is_new_vm(&sample);
        let coproc = roots.coproc.take();
        let mut eng = Engine {
            sample,
            roots,
            objs,
            obj,
            new_vm,
            finfo: HashMap::new(),
            unpack_cache: HashMap::new(),
            native_cache: HashMap::new(),
            ir: Vec::new(),
            decisions: Vec::new(),
            dpos: 0,
            new_points: Vec::new(),
            journal: None,
            gen: 0,
            temp_counter: 0,
            temp_pool: Vec::new(),
            steps: 0,
            max_steps: 300000,
            max_ir: 4000,
            type_syms: None,
            type_guesses: None,
            type_calls: 0,
            current_frame: None,
            desc_info: HashMap::new(),
            desc_keep: Vec::new(),
            rf_tables: HashSet::new(),
            mat_busy: HashSet::new(),
            builtins: HashMap::new(),
            globals: Value::Nil,
            string_meta: Value::Nil,
            lib_names: HashMap::new(),
            coproc,
            delegate: HashMap::new(),
            protect_obj: false,
            objfield_names: HashMap::new(),
            elem_of: HashMap::new(),
            htable: None,
            loop_fn: Value::Nil,
            handler_ids: HashSet::new(),
            loop_args0: Value::Nil,
            wrapper_fn: None,
            wrapper_elem: None,
            loop_elem: 0,
            closure_objs: HashMap::new(),
            native_objs: HashMap::new(),
            cff_objs: HashMap::new(),
            closure_parent: HashMap::new(),
            frame_of: HashMap::new(),
            frames: Vec::new(),
            pending: Vec::new(),
            keyed_closures: Vec::new(),
            dead_frames: Vec::new(),
            fox_keys: HashMap::new(),
            key_requests: Vec::new(),
            standins: Vec::new(),
            keyed_unit: false,
            protocol: None,
            hints: Rc::new(RefCell::new(HashMap::new())),
            constret: HashMap::new(),
            decode_swept: HashSet::new(),
            inner_map: HashMap::new(),
            main_closure: None,
            tempdefs: HashMap::new(),
            frame_counter: 0,
            call_hook_active: false,
            index_hook_active: false,
            closure_hook_active: false,
            key_probe_active: false,
            discover_state: None,
            setup_captured: None,
            setup_active: false,
            mono_state: None,
        };
        let globals = crate::vm::builtins_lua::make_globals(&mut eng);
        eng.globals = globals;
        if let Value::Table(g) = &eng.globals {
            let entries: Vec<(PyKey, Value)> = g.borrow().hash.items();
            for (k, val) in entries {
                if let (PyKey::Str(s), Value::Table(t)) = (k, val) {
                    eng.lib_names.insert(oid(&Value::Table(t)), s.to_string());
                }
            }
        }
        if eng.new_vm {
            let vals: Vec<Value> = eng.objs.values().cloned().collect();
            for val in vals {
                if let Value::Func(hf) = &val {
                    let (is_builtin, name) = {
                        let b = hf.borrow();
                        (b.kind == "builtin", b.name.clone())
                    };
                    if is_builtin {
                        if let Some(name) = name {
                            if let Some((prefix, suffix)) = name.split_once('.') {
                                if !engine_has_global(&eng, prefix) {
                                    if let Some(canon) = eng.canon_for_suffix(suffix) {
                                        hf.borrow_mut().name =
                                            Some(format!("{}.{}", canon, suffix));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let obj_entries: Vec<(PyKey, Value)> = match &eng.obj {
            Value::Table(t) => t.borrow().hash.items(),
            _ => Vec::new(),
        };
        for (k, val) in obj_entries {
            if matches!(&val, Value::Func(_)) {
                let kid = oid(&val);
                match k {
                    PyKey::Int(i) => {
                        eng.elem_of.insert(kid, i as i64);
                    }
                    other => {
                        eng.objfield_names.insert(kid, other);
                    }
                }
            }
        }
        eng.reinit()?;
        eng.init_lifter()?;
        Ok(eng)
    }

    fn reinit(&mut self) -> Res<()> {
        let entry_init = self.sample.entry_init.clone();
        let entry = self.sample.entry.clone();
        let names = collect_index_names(&entry_init);
        for n in &names {
            if let Some(idx) = self.sample.field_index.get(n).copied() {
                if let Value::Table(obj) = &self.obj {
                    let val = obj.borrow().hash.get(&PyKey::Int(idx as i128)).cloned();
                    if let Some(val) = val {
                        if !val.is_nil() {
                            obj.borrow_mut()
                                .hash
                                .set(PyKey::Str(Rc::from(n.clone())), val);
                        }
                    }
                }
            }
        }
        let ent = match self.sample.fields.get(&entry) {
            Some(e) => e.clone(),
            None => return Err(MvError::Loader(format!("missing helper {}", entry))),
        };
        let pv = match &*ent.k() {
            Kind::Function(f) => f.pvars.clone().unwrap_or_default(),
            _ => Vec::new(),
        };
        let mut env = Env::new();
        if let Some(p) = pv.first() {
            env.vars.set(var_id(p), cell(self.obj.clone()));
        }
        self.exec_block(&entry_init, &mut env)?;
        if let Value::Table(obj) = &self.obj {
            let items: Vec<(PyKey, Value)> = obj.borrow().hash.items();
            for (k, val) in items {
                if matches!(&val, Value::Func(_)) && !matches!(k, PyKey::Int(_)) {
                    self.objfield_names.insert(oid(&val), k);
                }
            }
        }
        self.protect_obj = true;
        self.delegate.clear();
        for n in &names {
            if let Value::Table(obj) = &self.obj {
                if let Some(Value::Closure(c)) = obj
                    .borrow()
                    .hash
                    .get(&PyKey::Str(Rc::from(n.clone())))
                    .cloned()
                {
                    self.delegate.insert(oid(&Value::Closure(c)), n.clone());
                }
            }
        }
        Ok(())
    }

    pub fn emit(&mut self, stat: Node) -> Res<()> {
        self.ir.push(IrItem::Stat(stat));
        if self.ir.len() > self.max_ir {
            return Err(MvError::Unsupported(
                "symbolic blow-up (too many IR statements)".into(),
            ));
        }
        Ok(())
    }

    pub fn mat(&mut self, e: Node) -> Res<Value> {
        let t = self.new_temp("v");
        self.emit(Assign(vec![v(&t)], vec![e.clone()]))?;
        t.borrow_mut().expr = Some(e);
        Ok(new_sym(v(&t)))
    }

    pub fn new_temp(&mut self, prefix: &str) -> Var {
        self.temp_counter += 1;
        let k = self.temp_counter;
        if k <= self.temp_pool.len() {
            let cur = self.temp_pool[k - 1].clone();
            let want = format!("{}{}", prefix, k);
            if var_name(&cur) == want {
                return cur;
            }
            let nv = irvar(&want, "tmp", None, None);
            self.temp_pool[k - 1] = nv.clone();
            return nv;
        }
        let nv = irvar(&format!("{}{}", prefix, k), "tmp", None, None);
        self.temp_pool.push(nv.clone());
        nv
    }

    pub fn to_ir(&mut self, val: &Value) -> Res<Node> {
        match val {
            Value::Nil => return Ok(Nil()),
            Value::Bool(b) => return Ok(if *b { TrueE() } else { FalseE() }),
            Value::Num(n) => return Ok(Number(*n)),
            Value::Str(s) => return Ok(String(s)),
            Value::Sym(s) => return Ok(s.e.clone()),
            Value::SymMulti(m) => return Ok(SelectN(m.var.clone(), m.offset + 1)),
            Value::Lin(l) => return Ok(lin_to_ir(l)),
            _ => {}
        }
        if let Value::Func(hf) = val {
            let (kind, name) = {
                let b = hf.borrow();
                (b.kind.clone(), b.name.clone())
            };
            if kind == "builtin" {
                return Ok(builtin_expr(&name.unwrap_or_default()));
            }
        }
        if let Value::Table(t) = val {
            let tag = t.borrow().tag.clone();
            if let Some(tag) = &tag {
                if let Some(name) = tag.strip_prefix("LIB:") {
                    if name == "_G" {
                        return Ok(Call(Name("getfenv", None), vec![]));
                    }
                    let canon = self.lib_canon(t);
                    let name = canon.unwrap_or_else(|| name.to_string());
                    return Ok(Name(&name, None));
                }
            }
        }
        if self.closure_hook_active {
            if let Some(r) = self.closure_hook_dispatch(val)? {
                return Ok(r);
            }
        }
        match val {
            Value::Table(t) => {
                let (tag, escaped, fresh) = {
                    let b = t.borrow();
                    (b.tag.clone(), b.escaped.clone(), b.fresh)
                };
                if let Some(e) = escaped {
                    return Ok(e.clone());
                }
                if fresh && tag.is_none() {
                    return self.materialize_table(t, None);
                }
                Err(MvError::Unsupported(format!(
                    "cannot materialise {}",
                    display(val)
                )))
            }
            Value::VarBox(b) => Ok(v(&b.borrow().var)),
            _ => Err(MvError::Unsupported(format!(
                "cannot materialise {}",
                display(val)
            ))),
        }
    }

    pub fn table_constructor(&mut self, t: &HTable) -> Res<Node> {
        let mut fields: Vec<Field> = Vec::new();
        let mut n: i128 = 0;
        loop {
            let has = match t.hash.get(&PyKey::Int(n + 1)) {
                Some(v) => !v.is_nil(),
                None => false,
            };
            if !has {
                break;
            }
            n += 1;
        }
        for k in 1..=n {
            let val = t.hash.get(&PyKey::Int(k)).cloned().unwrap_or(Value::Nil);
            let e = self.to_ir(&val)?;
            fields.push(Field(FieldKind::Pos, None, e));
        }
        let mut mt = t.multi_tail.clone();
        if let Some(x) = &mt {
            if x.0 == (n as i64) + 1 {
                fields.push(Field(FieldKind::Pos, None, multi_expr(&x.1)));
                mt = None;
            }
        }
        let entries: Vec<(PyKey, Value)> = t.hash.items();
        for (k, val) in entries {
            if val.is_nil() {
                continue;
            }
            if let PyKey::Int(i) = k {
                if 1 <= i && i <= n {
                    continue;
                }
            }
            let ke = self.to_ir(&py_key_value(&k))?;
            let ve = self.to_ir(&val)?;
            fields.push(Field(FieldKind::Expr, Some(ke), ve));
        }
        if mt.is_some() {
            return Err(MvError::Unsupported("table with detached open list".into()));
        }
        Ok(Table(fields))
    }

    pub fn materialize_table(&mut self, t: &Rc<RefCell<HTable>>, var: Option<Var>) -> Res<Node> {
        let tid = oid(&Value::Table(t.clone()));
        if self.mat_busy.contains(&tid) {
            return Err(MvError::Unsupported(
                "cyclic table escaping into the program".into(),
            ));
        }
        let vv = match var {
            Some(v) => v,
            None => self.new_temp("tbl"),
        };
        self.mat_busy.insert(tid);
        let e = {
            let b = t.borrow();
            self.table_constructor(&b)
        };
        self.mat_busy.remove(&tid);
        let e = e?;
        self.emit(Assign(vec![v(&vv)], vec![e]))?;
        t.borrow_mut().escaped = Some(v(&vv));
        Ok(v(&vv))
    }

    pub fn decide(&mut self, cond: &Value) -> Res<bool> {
        if matches!(cond, Value::Sym(_) | Value::SymMulti(_)) {
            let e = self.to_ir(cond)?;
            let d = if self.dpos < self.decisions.len() {
                self.decisions[self.dpos]
            } else {
                self.decisions.push(true);
                self.new_points.push(self.dpos);
                true
            };
            self.dpos += 1;
            self.ir.push(IrItem::Branch(e, d));
            return Ok(d);
        }
        Ok(truthy(cond))
    }

    pub fn info_for(&mut self, func: &Node) -> Res<()> {
        if self.finfo.contains_key(&func.id) {
            return Ok(());
        }
        let (simple_env, no_nested) = environment_shape(func);
        let body = match &*func.k() {
            Kind::Function(f) => f.body.clone(),
            _ => Vec::new(),
        };
        let mut cfg: Option<Rc<CFG>> = None;
        match crate::flattening::cff::unflatten(func, None) {
            Ok(Some(mut c)) => {
                c.simplify();
                crate::ir::opt::optimize(&mut c, Some(func));
                cfg = Some(Rc::new(c));
            }
            Ok(None) | Err(_) => {}
        }
        self.finfo.insert(
            func.id,
            FuncInfo {
                func: func.clone(),
                cfg,
                body: Rc::new(body),
                simple_env,
                raw_locals: simple_env && no_nested,
                no_nested,
                calls: 0,
            },
        );
        Ok(())
    }

    pub fn element_inner(&self, elem: i64) -> Res<(Node, Node)> {
        let el = match self.sample.elements.get((elem - 1) as usize) {
            Some(e) => e.clone(),
            None => return Err(MvError::Lift(format!("missing element {}", elem))),
        };
        let inner = match &*el.k() {
            Kind::Function(f) if !f.body.is_empty() => match &*f.body[0].k() {
                Kind::Return { exprs } if !exprs.is_empty() => exprs[0].clone(),
                _ => return Err(MvError::Lift("bad element".into())),
            },
            _ => return Err(MvError::Lift("bad element".into())),
        };
        Ok((inner, el))
    }

    pub fn call(&mut self, fn_: Value, args: Vec<Value>) -> Res<Vec<Value>> {
        self.steps += 1;
        if self.steps > self.max_steps {
            return Err(MvError::Unsupported("step limit exceeded".into()));
        }
        if self.call_hook_active {
            if let Some(r) = self.call_hook_dispatch(&fn_, &args)? {
                return Ok(r);
            }
        }
        self.call_inner(fn_, args)
    }

    fn call_inner(&mut self, fn_: Value, args: Vec<Value>) -> Res<Vec<Value>> {
        match &fn_ {
            Value::Closure(clo) => {
                let cid = oid(&fn_);
                if self.coproc.is_some() {
                    if let Some(name) = self.delegate.get(&cid).cloned() {
                        if self.key_probe_active && self.key_probe_dispatch(&name, &args)? {
                            return Err(MvError::EnvKeyed(
                                "encrypted prototype requires a runtime key".into(),
                            ));
                        }
                        let ok = args.iter().all(is_plain);
                        if ok {
                            let sargs: Option<Vec<crate::vm::runtime::SerVal>> =
                                args.iter().map(value_to_ser).collect();
                            let res = match sargs {
                                Some(sa) => {
                                    let cp = self.coproc.as_mut().unwrap();
                                    cp.call(&name, &sa, 60)
                                }
                                None => Err(crate::vm::runtime::RuntimeError_::ProtocolError(
                                    "luau co-process: non-scalar argument".into(),
                                )),
                            };
                            match res {
                                Ok((vals, nonscalar)) => {
                                    if !nonscalar {
                                        return Ok(vals.into_iter().map(ser_to_value).collect());
                                    }
                                    self.delegate.remove(&cid);
                                }
                                Err(crate::vm::runtime::RuntimeError_::Io(_)) => {
                                    self.coproc = None;
                                }
                                Err(e) => {
                                    let msg = e.to_string();
                                    if let Some(m) = msg.strip_prefix("helper error: ") {
                                        if decode_fault(m) {
                                            return Err(MvError::EnvKeyed(m.to_string()));
                                        }
                                        return Err(MvError::Lua(Value::Str(Rc::from(m))));
                                    }
                                    if msg.starts_with("luau co-process") {
                                        self.coproc = None;
                                    } else {
                                        return Err(MvError::Runtime(msg));
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(native) = self.native_unpack(&clo.func, &clo.env) {
                    return self.call_native(native, args);
                }
                self.run_function(&clo.func, clo.env.clone(), args)
            }
            Value::Func(hf) => {
                let (kind, name, elem, hboxes, hobj) = {
                    let b = hf.borrow();
                    (
                        b.kind.clone(),
                        b.name.clone(),
                        b.elem,
                        b.boxes.clone(),
                        b.obj.clone(),
                    )
                };
                if kind == "builtin" {
                    let name = name.unwrap_or_default();
                    if let Some(impl_) = self.builtins.get(&name).copied() {
                        return impl_(self, args);
                    }
                    return Err(MvError::Unsupported(format!("builtin {}", name)));
                }
                if kind == "elem" {
                    let elem = elem.unwrap_or(0);
                    let (inner, el) = self.element_inner(elem)?;
                    let mut env = Env::new();
                    let pv = match &*el.k() {
                        Kind::Function(f) => f.pvars.clone().unwrap_or_default(),
                        _ => Vec::new(),
                    };
                    if let Some(p0) = pv.first() {
                        env.vars
                            .set(var_id(p0), cell(hobj.clone().unwrap_or(Value::Nil)));
                    }
                    if let Some(p1) = pv.get(1) {
                        env.vars
                            .set(var_id(p1), cell(hboxes.clone().unwrap_or(Value::Nil)));
                    }
                    if let Some(native) = self.native_unpack(&inner, &env.vars) {
                        return self.call_native(native, args);
                    }
                    return self.run_function(&inner, env.vars, args);
                }
                if kind == "unknown" || kind == "factory" {
                    let fid = oid(&fn_);
                    if let Some(idx) = self.elem_of.get(&fid).copied() {
                        if let Some(el) = self.sample.elements.get((idx - 1) as usize).cloned() {
                            if matches!(&*el.k(), Kind::Function(_)) {
                                if let Some(native) = self.native_helper(&el) {
                                    return self.call_native(native, args);
                                }
                                return self.run_function(&el, PyDict::new(), args);
                            }
                        }
                    }
                    if let Some(name) = self.objfield_names.get(&fid).cloned() {
                        if let PyKey::Str(nm) = &name {
                            if let Some(impl_) = self.special_objfield(nm, &fn_) {
                                return self.call_native(impl_, args);
                            }
                            if let Some(el) = self.sample.fields.get(nm.as_ref()).cloned() {
                                if matches!(&*el.k(), Kind::Function(_)) {
                                    return self.run_function(&el, PyDict::new(), args);
                                }
                            }
                        }
                    }
                    if kind == "factory" {
                        let e = elem.unwrap_or(0);
                        if let Some(el) = self.sample.elements.get((e - 1) as usize).cloned() {
                            return self.run_function(&el, PyDict::new(), args);
                        }
                    }
                    return Err(MvError::Unsupported(format!(
                        "unknown function {}",
                        display(&fn_)
                    )));
                }
                Err(MvError::Unsupported(format!(
                    "unknown function {}",
                    display(&fn_)
                )))
            }
            Value::Sym(_) | Value::SymMulti(_) => {
                let fe = self.to_ir(&fn_)?;
                self.symbolic_call(fe, args)
            }
            Value::Table(t) => {
                let meta = t.borrow().meta.clone();
                if let Some(meta) = meta {
                    let c = self.rawget(&meta, &Value::Str(Rc::from("__call")))?;
                    if !c.is_nil() {
                        let mut a2 = vec![fn_.clone()];
                        a2.extend(args);
                        return self.call(c, a2);
                    }
                }
                Err(MvError::Lua(Value::Str(Rc::from(format!(
                    "attempt to call a {} value",
                    lua_type(&fn_).unwrap_or("nil")
                )))))
            }
            _ => Err(MvError::Lua(Value::Str(Rc::from(format!(
                "attempt to call a {} value",
                lua_type(&fn_).unwrap_or("nil")
            ))))),
        }
    }

    pub fn call_native(&mut self, native: NativeFn, args: Vec<Value>) -> Res<Vec<Value>> {
        match native {
            NativeFn::Unpack { k1, start, k2 } => {
                let t = args.first().cloned().unwrap_or(Value::Nil);
                let a = self.index(&t, &Value::Num(Num::Int(Int128::from_i128(k1))))?;
                let b = self.index(&t, &Value::Num(Num::Int(Int128::from_i128(k2))))?;
                crate::vm::builtins_lua::b_unpack(
                    self,
                    vec![a, Value::Num(Num::Int(Int128::from_i128(start))), b],
                )
            }
            NativeFn::TableUnpack => crate::vm::builtins_lua::b_unpack(self, args),
            NativeFn::StoreValues => {
                let mut a = args;
                while a.len() < 2 {
                    a.push(Value::Nil);
                }
                let k = a[1].clone();
                let kk = match k {
                    Value::Num(Num::Int(i)) => (i).to_i128() as i64,
                    Value::Num(Num::Float(f)) => f as i64,
                    _ => return Err(MvError::Unsupported("symbolic list store index".into())),
                };
                let rest = a[2..].to_vec();
                self.store_values(&a[0], kk, rest, false)?;
                Ok(vec![])
            }
            NativeFn::CallClosure(clo) => self.call(clo, args),
        }
    }

    pub fn symbolic_call(&mut self, fexpr: Node, args: Vec<Value>) -> Res<Vec<Value>> {
        let t = self.new_temp("t");
        let air = self.args_ir(&args)?;
        self.emit(MultiAssign(t.clone(), Call(fexpr, air)))?;
        Ok(vec![Value::SymMulti(Rc::new(SymMulti {
            var: t,
            offset: 0,
        }))])
    }

    pub fn args_ir(&mut self, args: &[Value]) -> Res<Vec<Node>> {
        let mut out = Vec::new();
        let n = args.len();
        for (i, a) in args.iter().enumerate() {
            if let Value::SymMulti(m) = a {
                if i == n - 1 {
                    out.push(multi_expr(m));
                    continue;
                }
            }
            out.push(self.to_ir(a)?);
        }
        Ok(out)
    }

    pub fn run_function(
        &mut self,
        func: &Node,
        env: PyDict<u64, Cell>,
        args: Vec<Value>,
    ) -> Res<Vec<Value>> {
        self.info_for(func)?;
        let (simple_env, body, cfg) = {
            let fi = self.finfo.get(&func.id).unwrap();
            (fi.simple_env, fi.body.clone(), fi.cfg.clone())
        };
        let (is_vararg, pvars) = match &*func.k() {
            Kind::Function(f) => (f.is_vararg, f.pvars.clone().unwrap_or_default()),
            _ => (false, Vec::new()),
        };
        let mut newenv = Env::new();
        newenv.vars = if simple_env {
            PyDict::new()
        } else {
            env.clone()
        };
        let n = pvars.len();
        let fixed = expand_values(&args, n);
        if is_vararg {
            let rest: Vec<Value> = if let Some(Value::SymMulti(last)) = args.last() {
                if args.len() <= n {
                    let off = last.offset + (n as i64 - args.len() as i64 + 1);
                    vec![Value::SymMulti(Rc::new(SymMulti {
                        var: last.var.clone(),
                        offset: off,
                    }))]
                } else {
                    args[n..].to_vec()
                }
            } else {
                args[n.min(args.len())..].to_vec()
            };
            newenv.varargs = rest;
        }
        for (i, var) in pvars.iter().enumerate() {
            let val = fixed.get(i).cloned().unwrap_or(Value::Nil);
            newenv.vars.set(var_id(var), cell(val));
        }
        let result = crate::vm::enginemono::exec_compiled_function(
            self,
            func,
            cfg.as_ref(),
            &body,
            &mut newenv,
        );
        match result {
            Ok(()) => Ok(Vec::new()),
            Err(MvError::ReturnEx(vals)) => Ok(vals),
            Err(e) => Err(e),
        }
    }

    pub fn exec_block(&mut self, stats: &[Node], env: &mut Env) -> Res<()> {
        for s in stats {
            self.exec_stat(s, env)?;
        }
        Ok(())
    }

    pub fn assign_target(
        &mut self,
        tg: &Node,
        val: Value,
        env: &mut Env,
        tobj: Option<Value>,
        tkey: Option<Value>,
    ) -> Res<()> {
        match &*tg.k() {
            Kind::Name { name, var } => match var {
                None => {
                    if let Value::Table(g) = &self.globals.clone() {
                        g.borrow_mut()
                            .hash
                            .set(PyKey::Str(Rc::from(name.clone())), val);
                    }
                    Ok(())
                }
                Some(var) => {
                    let id = var_id(var);
                    match env.vars.get_mut(&id) {
                        Some(c) => {
                            cell_set(c, val);
                        }
                        None => {
                            env.vars.set(id, cell(val));
                        }
                    }
                    Ok(())
                }
            },
            _ => {
                let o = tobj.unwrap_or(Value::Nil);
                let k = tkey.unwrap_or(Value::Nil);
                self.setindex(&o, &k, &val)
            }
        }
    }

    pub fn exec_stat(&mut self, s: &Node, env: &mut Env) -> Res<()> {
        let k = s.k();
        match &*k {
            Kind::Assign { targets, exprs } => {
                let mut pre: Vec<(Option<Value>, Option<Value>)> = Vec::new();
                for tg in targets.iter() {
                    if let Kind::Index { obj, key } = &*tg.k() {
                        let o = self.eval(obj, env)?;
                        let kk = self.eval(key, env)?;
                        pre.push((Some(o), Some(kk)));
                    } else {
                        pre.push((None, None));
                    }
                }
                let vals = self.eval_list(&exprs, env, Some(targets.len()))?;
                for i in (0..targets.len()).rev() {
                    let val = vals.get(i).cloned().unwrap_or(Value::Nil);
                    let (o, kk) = pre[i].clone();
                    self.assign_target(&targets[i], val, env, o, kk)?;
                }
                Ok(())
            }
            Kind::Local(l) => {
                let vals = if !l.exprs.is_empty() {
                    self.eval_list(&l.exprs, env, Some(l.names.len()))?
                } else {
                    Vec::new()
                };
                if let Some(vars) = &l.vars {
                    for (i, var) in vars.iter().enumerate() {
                        env.vars.set(
                            var_id(var),
                            cell(vals.get(i).cloned().unwrap_or(Value::Nil)),
                        );
                    }
                }
                Ok(())
            }
            Kind::CallStat { call } => {
                self.eval_call(call, env)?;
                Ok(())
            }
            Kind::CompoundAssign { op, target, expr } => {
                if matches!(&*target.k(), Kind::Name { .. }) {
                    let cur = self.eval(target, env)?;
                    let e = self.eval(expr, env)?;
                    let nv = self.binop(op.as_str(), &cur, &e)?;
                    self.assign_target(target, nv, env, None, None)?;
                } else {
                    let (obj, key) = match &*target.k() {
                        Kind::Index { obj, key } => (obj.clone(), key.clone()),
                        _ => return Err(MvError::Unsupported("compound assign target".into())),
                    };
                    let o = self.eval(&obj, env)?;
                    let kk = self.eval(&key, env)?;
                    let cur = self.index(&o, &kk)?;
                    let e = self.eval(expr, env)?;
                    let nv = self.binop(op.as_str(), &cur, &e)?;
                    self.setindex(&o, &kk, &nv)?;
                }
                Ok(())
            }
            Kind::If(st) => {
                for (c, b) in st.tests.iter().zip(st.blocks.iter()) {
                    let cv = self.eval(c, env)?;
                    if self.decide(&cv)? {
                        self.exec_block(b, env)?;
                        return Ok(());
                    }
                }
                if let Some(o) = &st.orelse {
                    self.exec_block(o, env)?;
                }
                Ok(())
            }
            Kind::While { cond, body } => {
                let cond = cond.clone();
                let body = body.clone();
                loop {
                    let cv = self.eval(&cond, env)?;
                    if !self.decide(&cv)? {
                        break;
                    }
                    match self.exec_block(&body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                    self.steps += 1;
                    if self.steps > self.max_steps {
                        return Err(MvError::Unsupported("step limit exceeded".into()));
                    }
                }
                Ok(())
            }
            Kind::Repeat { body, cond } => {
                let body = body.clone();
                let cond = cond.clone();
                loop {
                    match self.exec_block(&body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                    let cv = self.eval(&cond, env)?;
                    if self.decide(&cv)? {
                        break;
                    }
                    self.steps += 1;
                    if self.steps > self.max_steps {
                        return Err(MvError::Unsupported("step limit exceeded".into()));
                    }
                }
                Ok(())
            }
            Kind::NumFor(st) => {
                let a = self.eval(&st.start, env)?;
                let b = self.eval(&st.stop, env)?;
                let c = match &st.step {
                    Some(e) => self.eval(e, env)?,
                    None => Value::Num(Num::Int(Int128::from_i128(1))),
                };
                let (mut i, bn, cn) = match (&a, &b, &c) {
                    (Value::Num(x), Value::Num(y), Value::Num(z)) => (*x, *y, *z),
                    _ => {
                        return Err(MvError::Unsupported(
                            "symbolic numeric for in runtime code".into(),
                        ))
                    }
                };
                let var = st.vars.clone().unwrap_or_default().first().cloned();
                loop {
                    let go = if num_gt0(cn) {
                        num_le(i, bn)
                    } else {
                        num_ge(i, bn)
                    };
                    if !go {
                        break;
                    }
                    if let Some(var) = &var {
                        env.vars.set(var_id(var), cell(Value::Num(i)));
                    }
                    match self.exec_block(&st.body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                    i = num_add(i, cn);
                    self.steps += 1;
                    if self.steps > self.max_steps {
                        return Err(MvError::Unsupported("step limit exceeded".into()));
                    }
                }
                Ok(())
            }
            Kind::GenFor(st) => {
                let vals = self.eval_list(&st.exprs, env, Some(3))?;
                let f = vals[0].clone();
                let mut ctl = vals[2].clone();
                loop {
                    let rs = self.call(f.clone(), vec![vals[1].clone(), ctl.clone()])?;
                    let rs = expand_values(&rs, st.vars.clone().unwrap_or_default().len());
                    if rs[0].is_nil() {
                        break;
                    }
                    if is_sym(&rs[0]) {
                        return Err(MvError::Unsupported(
                            "symbolic generic for in runtime code".into(),
                        ));
                    }
                    ctl = rs[0].clone();
                    let vars = st.vars.clone().unwrap_or_default();
                    for (i, var) in vars.iter().enumerate() {
                        let val = rs.get(i).cloned().unwrap_or(Value::Nil);
                        env.vars.set(var_id(var), cell(val));
                    }
                    match self.exec_block(&st.body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            }
            Kind::Do { body } => {
                let body = body.clone();
                self.exec_block(&body, env)
            }
            Kind::Return { exprs } => {
                let vals = self.eval_list(exprs, env, None)?;
                Err(MvError::ReturnEx(vals))
            }
            Kind::Break => Err(MvError::BreakEx),
            Kind::Continue => Err(MvError::ContinueEx),
            Kind::LocalFunction(st) => {
                let c = cell(Value::Nil);
                let vars = st.vars.clone().unwrap_or_default();
                if let Some(var) = vars.first() {
                    env.vars.set(var_id(var), c.clone());
                }
                cell_set(
                    &c,
                    Value::Closure(Rc::new(LClosure {
                        func: st.func.clone(),
                        env: env.vars.clone(),
                        varargs: None,
                        tag: None,
                    })),
                );
                Ok(())
            }
            Kind::FunctionStat { target, func, .. } => {
                let target = target.clone();
                let func = func.clone();
                let clo = Value::Closure(Rc::new(LClosure {
                    func,
                    env: env.vars.clone(),
                    varargs: None,
                    tag: None,
                }));
                if matches!(&*target.k(), Kind::Name { .. }) {
                    self.assign_target(&target, clo, env, None, None)
                } else if let Kind::Index { obj, key } = &*target.k() {
                    let o = self.eval(obj, env)?;
                    let kk = self.eval(key, env)?;
                    self.setindex(&o, &kk, &clo)
                } else {
                    Err(MvError::Unsupported("function statement target".into()))
                }
            }
            Kind::Comment { .. } => Ok(()),
            _ => Err(MvError::Unsupported(format!("statement {}", kind_name(&k)))),
        }
    }

    pub fn eval_list(
        &mut self,
        exprs: &[Node],
        env: &mut Env,
        want: Option<usize>,
    ) -> Res<Vec<Value>> {
        let mut out: Vec<Value> = Vec::new();
        let n = exprs.len();
        for (i, e) in exprs.iter().enumerate() {
            if i == n - 1
                && matches!(
                    &*e.k(),
                    Kind::Call { .. } | Kind::Method { .. } | Kind::Vararg
                )
            {
                let vals = self.eval_multi(e, env)?;
                out.extend(vals);
            } else {
                out.push(self.eval(e, env)?);
            }
        }
        if let Some(w) = want {
            out = expand_values(&out, w);
        }
        Ok(out)
    }

    pub fn eval_multi(&mut self, e: &Node, env: &mut Env) -> Res<Vec<Value>> {
        if matches!(&*e.k(), Kind::Vararg) {
            return Ok(env.varargs.clone());
        }
        self.eval_call(e, env)
    }

    pub fn eval_call(&mut self, e: &Node, env: &mut Env) -> Res<Vec<Value>> {
        if let Kind::Method(d) = &*e.k() {
            let MethodData { obj, name, args } = &**d;
            let o = self.eval(obj, env)?;
            let f = self.index(&o, &Value::Str(Rc::from(name.clone())))?;
            let mut a = vec![o];
            let rest = self.eval_list(&args.clone(), env, None)?;
            a.extend(rest);
            return self.call(f, a);
        }
        if let Kind::Call { func, args } = &*e.k() {
            let f = self.eval(func, env)?;
            let a = self.eval_list(&args.clone(), env, None)?;
            return self.call(f, a);
        }
        Err(MvError::Unsupported("not a call".into()))
    }

    pub fn eval(&mut self, e: &Node, env: &mut Env) -> Res<Value> {
        let k = e.k();
        match &*k {
            Kind::Name { name, var } => {
                if let Some(var) = var {
                    return match env.vars.get(&var_id(var)) {
                        Some(c) => Ok(cell_get(c)),
                        None => Err(MvError::Unsupported(format!("unbound variable {}", name))),
                    };
                }
                self.index(&self.globals.clone(), &Value::Str(Rc::from(name.clone())))
            }
            Kind::Number(n) => Ok(Value::Num(n.to_num())),
            Kind::Str(s) => Ok(Value::Str(s.clone())),
            Kind::Index { obj, key } => {
                let o = self.eval(obj, env)?;
                let kk = self.eval(key, env)?;
                self.index(&o, &kk)
            }
            Kind::Call { .. } | Kind::Method { .. } => {
                let vals = self.eval_call(e, env)?;
                Ok(first_value(&vals))
            }
            Kind::BinOp { op, left, right } => {
                if *op == "and" {
                    let a = self.eval(left, env)?;
                    if is_sym(&a) {
                        return self.sym_logic("and", a, right, env);
                    }
                    return if truthy(&a) {
                        self.eval(right, env)
                    } else {
                        Ok(a)
                    };
                }
                if *op == "or" {
                    let a = self.eval(left, env)?;
                    if is_sym(&a) {
                        return self.sym_logic("or", a, right, env);
                    }
                    return if truthy(&a) {
                        Ok(a)
                    } else {
                        self.eval(right, env)
                    };
                }
                let a = self.eval(left, env)?;
                let b = self.eval(right, env)?;
                self.binop(op.as_str(), &a, &b)
            }
            Kind::UnOp { op, operand } => {
                let a = self.eval(operand, env)?;
                self.unop(op.as_str(), &a)
            }
            Kind::Nil => Ok(Value::Nil),
            Kind::TrueE => Ok(Value::Bool(true)),
            Kind::FalseE => Ok(Value::Bool(false)),
            Kind::Paren { expr } => self.eval(expr, env),
            Kind::Vararg => Ok(first_value(&env.varargs)),
            Kind::Function(_) => Ok(Value::Closure(Rc::new(LClosure {
                func: e.clone(),
                env: env.vars.clone(),
                varargs: None,
                tag: None,
            }))),
            Kind::Table(fields) => self.make_table(fields, env),
            Kind::IfExpr(d) => {
                let IfExprData {
                    conds,
                    values,
                    orelse,
                } = &**d;
                let conds = conds.clone();
                let values = values.clone();
                for (c, vv) in conds.iter().zip(values.iter()) {
                    let cv = self.eval(c, env)?;
                    if self.decide(&cv)? {
                        return self.eval(vv, env);
                    }
                }
                let o = orelse.clone();
                self.eval(&o, env)
            }
            _ => Err(MvError::Unsupported(format!(
                "expression {}",
                kind_name(&k)
            ))),
        }
    }

    fn sym_logic(&mut self, op: &str, a: Value, right: &Node, env: &mut Env) -> Res<Value> {
        if self.decide(&a)? {
            if op == "and" {
                self.eval(right, env)
            } else {
                Ok(a)
            }
        } else if op == "and" {
            Ok(a)
        } else {
            self.eval(right, env)
        }
    }

    fn note_desc(&mut self, t: &Rc<RefCell<HTable>>) {
        let items: Vec<(PyKey, Value)> = t.borrow().hash.items();
        let mut rf: Option<Rc<RefCell<RegFile>>> = None;
        let mut ints: Vec<i64> = Vec::new();
        for (_k, val) in items {
            if let Value::RegFile(r) = val {
                rf = Some(r);
            } else if let Value::Num(Num::Int(i)) = val {
                ints.push((i).to_i128() as i64);
            }
        }
        if let (Some(rf), true) = (rf, ints.len() == 1) {
            let id = oid(&Value::Table(t.clone()));
            self.desc_info.insert(id, (rf, ints[0]));
            self.desc_keep.push(Value::Table(t.clone()));
        }
    }

    fn make_table(&mut self, fields: &[Field], env: &mut Env) -> Res<Value> {
        let mut t = HTable::new(None, None);
        t.fresh = true;
        t.born = self.gen;
        let mut idx: i64 = 1;
        let n = fields.len();
        for (i, Field(kind, key, val)) in fields.iter().enumerate() {
            if *kind == FieldKind::Pos {
                if i == n - 1
                    && matches!(
                        &*val.k(),
                        Kind::Call { .. } | Kind::Method { .. } | Kind::Vararg
                    )
                {
                    let vals = self.eval_multi(val, env)?;
                    for x in vals {
                        if let Value::SymMulti(m) = &x {
                            t.multi_tail = Some(std::rc::Rc::new((idx, m.clone())));
                            break;
                        }
                        if !x.is_nil() {
                            t.hash.set(PyKey::Int(idx as i128), x);
                        }
                        idx += 1;
                    }
                } else {
                    let x = self.eval(val, env)?;
                    if !x.is_nil() {
                        t.hash.set(PyKey::Int(idx as i128), x);
                    }
                    idx += 1;
                }
            } else {
                let kk: Value = if *kind == FieldKind::Named {
                    match key.as_ref().and_then(node_str) {
                        Some(s) => Value::Str(s),
                        None => Value::Nil,
                    }
                } else {
                    match key {
                        Some(kn) => self.eval(kn, env)?,
                        None => Value::Nil,
                    }
                };
                let x = self.eval(val, env)?;
                if !x.is_nil() {
                    t.hash.set(PyKey::from_value(&kk), x);
                }
            }
        }
        let rc = Rc::new(RefCell::new(t));
        crate::vm::value::track_rc(&rc);
        self.finish_table(&rc);
        Ok(Value::Table(rc))
    }

    fn finish_table(&mut self, t: &Rc<RefCell<HTable>>) {
        let has_rf = t
            .borrow()
            .hash
            .values()
            .into_iter()
            .any(|v| matches!(v, Value::RegFile(_)));
        if has_rf {
            self.rf_tables.insert(oid(&Value::Table(t.clone())));
            self.desc_keep.push(Value::Table(t.clone()));
            self.note_desc(t);
        }
    }
}

fn collect_index_names(stats: &[Node]) -> Vec<String> {
    let mut names = Vec::new();
    for st in stats {
        for n in walk(st) {
            if let Kind::Assign { targets, .. } = &*n.k() {
                for tg in targets.iter() {
                    if let Kind::Index { key, .. } = &*tg.k() {
                        if let Kind::Str(s) = &*key.k() {
                            names.push(s.to_string());
                        }
                    }
                }
            }
        }
    }
    names
}

fn engine_has_global(eng: &Engine, name: &str) -> bool {
    if let Value::Table(g) = &eng.globals {
        g.borrow().hash.get(&PyKey::Str(Rc::from(name))).is_some()
    } else {
        false
    }
}

pub fn py_key_value(k: &PyKey) -> Value {
    match k {
        PyKey::Nil => Value::Nil,
        PyKey::Int(i) => Value::Num(Num::Int(Int128::from_i128(*i))),
        PyKey::Float(bits) => Value::Num(Num::Float(f64::from_bits(*bits))),
        PyKey::Str(s) => Value::Str(s.clone()),
        PyKey::Obj(v) => (**v).clone(),
    }
}

pub fn environment_shape(func: &Node) -> (bool, bool) {
    let (body, pvars) = match &*func.k() {
        Kind::Function(f) => (f.body.clone(), f.pvars.clone().unwrap_or_default()),
        _ => (Vec::new(), Vec::new()),
    };
    let mut declared: HashSet<u64> = pvars.iter().map(var_id).collect();
    let mut refs: HashSet<u64> = HashSet::new();
    for node in walk_block(&body) {
        match &*node.k() {
            Kind::Name { var: Some(vv), .. } => {
                refs.insert(var_id(vv));
            }
            Kind::Local(l) => {
                for vv in l.vars.clone().unwrap_or_default() {
                    declared.insert(var_id(&vv));
                }
            }
            Kind::NumFor(s) => {
                for vv in s.vars.clone().unwrap_or_default() {
                    declared.insert(var_id(&vv));
                }
            }
            Kind::GenFor(s) => {
                for vv in s.vars.clone().unwrap_or_default() {
                    declared.insert(var_id(&vv));
                }
            }
            Kind::LocalFunction(s) => {
                for vv in s.vars.clone().unwrap_or_default() {
                    declared.insert(var_id(&vv));
                }
            }
            Kind::Function(_) => return (false, false),
            _ => {}
        }
    }
    (refs.is_subset(&declared), true)
}

fn decode_fault(msg: &str) -> bool {
    msg.contains("to 'unpack' (data string too short)")
        || msg.contains("string expected, got nil")
        || msg.contains("attempt to index a nil value")
        || msg.contains("attempt to perform arithmetic on a nil value")
        || msg.contains("attempt to get length of a nil value")
        || (msg.contains("attempt to compare") && msg.contains("with nil"))
}

pub fn num_gt0(n: Num) -> bool {
    match n {
        Num::Int(i) => i > 0,
        Num::Float(f) => f > 0.0,
    }
}

pub fn num_le(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x <= y,
        _ => a.as_f64() <= b.as_f64(),
    }
}

pub fn num_ge(a: Num, b: Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x >= y,
        _ => a.as_f64() >= b.as_f64(),
    }
}

pub fn num_add(a: Num, b: Num) -> Num {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => match x.checked_add(y) {
            Some(z) => Num::Int(z),
            None => Num::Float((x).to_i128() as f64 + (y).to_i128() as f64),
        },
        _ => Num::Float(a.as_f64() + b.as_f64()),
    }
}

pub fn value_to_ser(v: &Value) -> Option<crate::vm::runtime::SerVal> {
    match v {
        Value::Nil => Some(crate::vm::runtime::SerVal::Nil),
        Value::Bool(b) => Some(crate::vm::runtime::SerVal::Bool(*b)),
        Value::Num(Num::Int(i)) => Some(crate::vm::runtime::SerVal::Int((*i).to_i128())),
        Value::Num(Num::Float(f)) => Some(crate::vm::runtime::SerVal::Float(*f)),
        Value::Str(s) => Some(crate::vm::runtime::SerVal::Str(s.to_string())),
        _ => None,
    }
}

pub fn ser_to_value(s: crate::vm::runtime::SerVal) -> Value {
    match s {
        crate::vm::runtime::SerVal::Nil => Value::Nil,
        crate::vm::runtime::SerVal::Bool(b) => Value::Bool(b),
        crate::vm::runtime::SerVal::Int(i) => Value::Num(Num::Int(Int128::from_i128(i))),
        crate::vm::runtime::SerVal::Float(f) => Value::Num(Num::Float(f)),
        crate::vm::runtime::SerVal::Str(s) => Value::Str(Rc::from(s)),
        crate::vm::runtime::SerVal::Opaque(t) => Value::Opaque(t.into()),
    }
}

// Coded by prostone
