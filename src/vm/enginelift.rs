// LeakD deobfuscator - leakd.fr

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::cfg::{block as new_block, Block, Term, CFG};
use crate::ir::var::{irvar, v, var_id, var_name, FrameRef, Var};
use crate::syntax::ast::*;
use crate::vm::engine::*;
use crate::vm::value::*;

pub const KEYED_LOAD_STEPS: usize = 20_000_000;
pub const DECODE_SWEEP_STEPS: usize = 250_000;
pub const HINTLESS_IR: usize = 1000;

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum StateKey {
    Lin(i64, usize),
    Sym(String),
    Const(PyKey),
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub struct MultiKey(pub Option<(i64, i64)>);

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum NodeKey {
    End,
    Pc(i64, StateKey, MultiKey),
}

pub struct LiftCtx {
    pub nodes: HashMap<NodeKey, Block>,
    pub node_multis: HashMap<NodeKey, Option<(i64, Rc<SymMulti>)>>,
    pub node_tops: HashMap<NodeKey, Value>,
    pub work: Vec<(Block, i64, Value, Option<(i64, Rc<SymMulti>)>)>,
    pub hints: Rc<RefCell<HashMap<u64, HashMap<i64, Value>>>>,
}

pub enum Outcome {
    Ret(Vec<Node>),
    Exit,
    Crash,
    Error(Node),
    Next {
        pc: i64,
        top: Value,
        multi: Option<(i64, Rc<SymMulti>)>,
        nk: HashMap<i64, Value>,
    },
}

pub struct Path {
    pub decisions: Vec<bool>,
    pub ir: Vec<IrItem>,
    pub outcome: Outcome,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DiscOutcome {
    Returned,
    Second,
    Exit,
    Loop,
}

pub struct DiscResult {
    pub decisions: Vec<bool>,
    pub branches: Vec<(Node, bool)>,
    pub args1: Vec<Value>,
    pub args2: Vec<Value>,
    pub exitcall: Option<(Value, Vec<Value>)>,
    pub fetch_key: Option<Node>,
    pub outcome: DiscOutcome,
}

pub fn multi_key(m: &Option<(i64, Rc<SymMulti>)>) -> MultiKey {
    MultiKey(m.as_ref().map(|(b, sm)| (*b, sm.offset)))
}

pub fn state_key(top: &Value) -> StateKey {
    match top {
        Value::Lin(l) => StateKey::Lin(l.c, l.terms.len()),
        Value::Sym(s) => StateKey::Sym(expr_to_source(&s.e)),
        other => StateKey::Const(PyKey::from_value(other)),
    }
}

fn probe_lin(e: &Node, tempdefs: &HashMap<u64, Node>) -> Option<(i64, Vec<(String, i64)>)> {
    let k = e.k();
    match &*k {
        Kind::Number(n) if n.is_int() => Some((n.as_i128().unwrap() as i64, Vec::new())),
        Kind::Number(n) => match n.as_float() {
            Some(f) if f.fract() == 0.0 => Some((f as i64, Vec::new())),
            _ => None,
        },
        Kind::Name { var: Some(vv), .. } => {
            let d = vv.borrow();
            if &*d.kind == "probe" {
                return Some((0, vec![(d.name.to_string(), 1)]));
            }
            let id = d.id;
            drop(d);
            if let Some(def) = tempdefs.get(&id) {
                return probe_lin(def, tempdefs);
            }
            None
        }
        Kind::Paren { expr } => probe_lin(expr, tempdefs),
        Kind::BinOp { op, left, right } if *op == "+" || *op == "-" => {
            let a = probe_lin(left, tempdefs)?;
            let b = probe_lin(right, tempdefs)?;
            let s = if *op == "+" { 1 } else { -1 };
            let mut terms = a.1;
            for (name, co) in b.1 {
                if let Some(pos) = terms.iter().position(|(n, _)| *n == name) {
                    terms[pos].1 += s * co;
                    if terms[pos].1 == 0 {
                        terms.remove(pos);
                    }
                } else {
                    terms.push((name, s * co));
                }
            }
            Some((a.0 + s * b.0, terms))
        }
        _ => None,
    }
}

pub fn mentions_probe(v: &Value) -> bool {
    if let Value::Sym(s) = v {
        for n in walk(&s.e) {
            if let Kind::Name { var: Some(vv), .. } = &*n.k() {
                if &*vv.borrow().kind == "probe" {
                    return true;
                }
            }
        }
    }
    false
}

fn loose_eq(a: &Value, b: &Value) -> bool {
    raw_equal(a, b)
}

pub fn same_identity(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Num(x), Value::Num(y)) => {
            crate::vm::luaeval::lua_eq(&Value::Num(*x), &Value::Num(*y))
        }
        _ => same_obj(a, b) || (a.is_nil() && b.is_nil()),
    }
}

fn num_as_i64(v: &Value) -> Option<i64> {
    match v {
        Value::Num(Num::Int(i)) => Some((*i).to_i128() as i64),
        Value::Num(Num::Float(f)) if f.fract() == 0.0 => Some(*f as i64),
        _ => None,
    }
}

fn int_name(name: &str) -> Option<i64> {
    name.strip_prefix("__P")
        .and_then(|s| s.parse::<i64>().ok())
        .map(|v| v - 1)
}

impl Engine {
    pub fn call_hook_dispatch(&mut self, fn_: &Value, args: &[Value]) -> Res<Option<Vec<Value>>> {
        if self.mono_state.is_some() {
            if let Some(r) = crate::vm::enginemono::mono_call_hook(self, fn_, args)? {
                return Ok(Some(r));
            }
        }
        if self.setup_active {
            let is_loop = match fn_ {
                Value::Func(hf) => {
                    let b = hf.borrow();
                    b.kind == "elem" && b.elem == Some(self.loop_elem)
                }
                Value::Closure(c) => {
                    if let Ok((inner, _)) = self.element_inner(self.loop_elem) {
                        Rc::ptr_eq(&c.func, &inner)
                    } else {
                        false
                    }
                }
                _ => false,
            };
            if is_loop {
                self.setup_captured = Some(args.to_vec());
                return Err(MvError::PathEnd("loop".into()));
            }
            return Ok(None);
        }
        if let Some(ds) = &mut self.discover_state {
            if ds.handler_ids.contains(&oid(fn_)) {
                ds.rec_ncalls += 1;
                if ds.rec_ncalls == 1 {
                    ds.rec_args1 = args.to_vec();
                    let probes: Vec<Value> = ds.probes.iter().map(|p| new_sym(v(p))).collect();
                    return Ok(Some(probes));
                }
                ds.rec_args2 = args.to_vec();
                return Err(MvError::PathEnd("second".into()));
            }
            if args.iter().any(mentions_probe) {
                ds.rec_exitcall = Some((fn_.clone(), args.to_vec()));
                return Err(MvError::PathEnd("exit".into()));
            }
        }
        Ok(None)
    }

    pub fn index_hook_dispatch(&mut self, o: &Value, k: &Value) -> Res<HookRet> {
        if !self.index_hook_active {
            return Ok(HookRet::NoHook);
        }
        let Some(ds) = &mut self.discover_state else {
            return Ok(HookRet::NoHook);
        };
        if let Value::Table(t) = o {
            if let Value::Sym(s) = k {
                let is_ilist = match &ds.ilist {
                    Some(Value::Table(il)) => Rc::ptr_eq(il, t),
                    _ => false,
                };
                if is_ilist {
                    ds.fetch_key = Some(s.e.clone());
                    return Ok(HookRet::Val(ds.inst1.clone().unwrap_or(Value::Nil)));
                }
            }
            if !matches!(k, Value::Sym(_) | Value::SymMulti(_) | Value::Lin(_)) {
                let nk = PyKey::from_value(k);
                let v = t.borrow().hash.get(&nk).cloned().filter(|x| !x.is_nil());
                if let Some(v) = &v {
                    if ds.handler_ids.contains(&oid(v)) && ds.htable.is_none() {
                        ds.htable = Some(o.clone());
                        ds.opkey = Some(k.clone());
                        for (o2, k2, v2) in ds.hist.iter().rev() {
                            if loose_eq(v2, k) && matches!(o2, Value::Table(_)) {
                                ds.inst1 = Some(o2.clone());
                                ds.opfield = Some(k2.clone());
                                break;
                            }
                        }
                        let inst1 = ds.inst1.clone();
                        if let Some(inst1) = inst1 {
                            for (o3, k3, v3) in ds.hist.iter().rev() {
                                if same_identity(v3, &inst1) {
                                    ds.ilist = Some(o3.clone());
                                    ds.fetch1 = Some(k3.clone());
                                    break;
                                }
                            }
                        }
                    }
                }
                ds.hist
                    .push((o.clone(), k.clone(), v.unwrap_or(Value::Nil)));
                if ds.hist.len() > 50 {
                    ds.hist.remove(0);
                }
            }
        }
        Ok(HookRet::NoHook)
    }

    pub fn key_probe_dispatch(&mut self, name: &str, args: &[Value]) -> Res<bool> {
        Ok(self._is_symbolic_prototype_key(name, args))
    }

    fn _is_symbolic_prototype_key(&self, name: &str, args: &[Value]) -> bool {
        if self.keyed_unit || self.current_frame.is_none() {
            return false;
        }
        let direct = args.len() == 3
            && matches!(&args[0], Value::Str(s) if s.chars().count() >= 64)
            && matches!(&args[1], Value::Str(s) if s.chars().count() == 12)
            && matches!(&args[2], Value::Sym(_) | Value::SymMulti(_) | Value::Lin(_));
        let hashed = if args.len() == 1 {
            matches!(&args[0], Value::Sym(_) | Value::SymMulti(_) | Value::Lin(_))
        } else {
            false
        };
        let mut hashed = hashed;
        if hashed {
            if let Some(helper) = self.sample.fields.get(name) {
                let mut names: HashSet<String> = HashSet::new();
                for n in walk(helper) {
                    if let Kind::Name { name, .. } = &*n.k() {
                        names.insert(name.to_string());
                    }
                }
                hashed = names.contains("bit32") && names.contains("string");
            } else {
                hashed = false;
            }
        }
        if !(direct || hashed) {
            return false;
        }
        let root = match &self.current_frame {
            Some(fr) => fr.borrow().ctx.clone(),
            None => return false,
        };
        let mut seen: HashSet<u64> = HashSet::new();
        let mut queue: Vec<(Value, usize)> = vec![(root, 0)];
        while let Some((obj, depth)) = queue.pop() {
            let t = match &obj {
                Value::Table(t) => t.clone(),
                _ => continue,
            };
            if !seen.insert(oid(&obj)) {
                continue;
            }
            let values: Vec<Value> = t.borrow().hash.values();
            if direct {
                if args.len() > 1
                    && values.iter().any(|x| same_identity(x, &args[0]))
                    && values.iter().any(|x| same_identity(x, &args[1]))
                {
                    return true;
                }
            } else {
                let has12 = values
                    .iter()
                    .any(|x| matches!(x, Value::Str(s) if s.chars().count() == 12));
                let has64 = values
                    .iter()
                    .any(|x| matches!(x, Value::Str(s) if s.chars().count() >= 64));
                if has12 && has64 {
                    return true;
                }
            }
            if depth < 2 {
                for val in values {
                    if matches!(val, Value::Table(_)) {
                        queue.push((val, depth + 1));
                    }
                }
            }
        }
        false
    }

    pub fn closure_hook_dispatch(&mut self, v: &Value) -> Res<Option<Node>> {
        let ne = self.native_elem(v);
        if let Some(ne) = ne {
            let key = oid(v);
            if self._element_uses_vm(ne) {
                if !self.cff_objs.contains_key(&key) {
                    self.cff_objs.insert(key, (v.clone(), ne));
                    self.closure_parent.insert(key, self.current_frame.clone());
                    if self.keyed_unit {
                        self.keyed_closures.push(key);
                    }
                }
            } else if !self.native_objs.contains_key(&key) {
                self.native_objs.insert(key, (v.clone(), ne));
                self.closure_parent.insert(key, self.current_frame.clone());
            }
            return Ok(Some(ClosureExpr(Some(Key::Id(key)), None, None)));
        }
        if self.is_vm_closure(v) {
            let key = oid(v);
            if !self.closure_objs.contains_key(&key) {
                self.closure_objs.insert(key, v.clone());
                self.closure_parent.insert(key, self.current_frame.clone());
                self.pending.push(v.clone());
                if self.keyed_unit {
                    self.keyed_closures.push(key);
                }
            }
            return Ok(Some(ClosureExpr(Some(Key::Id(key)), None, None)));
        }
        Ok(None)
    }

    pub fn native_elem(&mut self, v: &Value) -> Option<i64> {
        let clo = match v {
            Value::Closure(c) => c,
            _ => return None,
        };
        if self.inner_map.is_empty() {
            let elements = self.sample.elements.clone();
            for (i, el) in elements.iter().enumerate() {
                let k = el.k();
                if let Kind::Function(f) = &*k {
                    if crate::vm::vmdump::factory_kind(el).is_some()
                        && (i as i64 + 1) != self.wrapper_elem.unwrap_or(-1)
                        && (i as i64 + 1) != self.loop_elem
                    {
                        if let Some(first) = f.body.first() {
                            let fk = first.k();
                            if let Kind::Return { exprs } = &*fk {
                                if let Some(inner) = exprs.first() {
                                    self.inner_map.insert(inner.id, i as i64 + 1);
                                }
                            }
                        }
                    }
                }
            }
        }
        self.inner_map.get(&clo.func.id).copied()
    }

    pub fn is_vm_closure(&self, v: &Value) -> bool {
        match v {
            Value::Closure(c) => {
                if let Some(we) = self.wrapper_elem {
                    if let Ok((inner, _)) = self.element_inner(we) {
                        return Rc::ptr_eq(&c.func, &inner);
                    }
                }
                false
            }
            Value::Func(hf) => {
                let b = hf.borrow();
                b.kind == "elem" && b.elem == self.wrapper_elem
            }
            _ => false,
        }
    }

    pub fn _element_uses_vm(&self, ne: i64) -> bool {
        let el = match self.sample.elements.get((ne - 1) as usize) {
            Some(e) => e.clone(),
            None => return false,
        };
        if crate::vm::vmdump::factory_kind(&el) == Some(7) {
            return false;
        }
        let (body, pv) = {
            let k = el.k();
            match &*k {
                Kind::Function(f) => (f.body.clone(), f.pvars.clone().unwrap_or_default()),
                _ => return false,
            }
        };
        if body.len() != 1 {
            return false;
        }
        let inner = {
            let k = body[0].k();
            match &*k {
                Kind::Return { exprs } if exprs.len() == 1 => exprs[0].clone(),
                _ => return false,
            }
        };
        let objvar = match pv.first() {
            Some(o) => o.clone(),
            None => return false,
        };
        let inner_body = match &*inner.k() {
            Kind::Function(f) => f.body.clone(),
            _ => return false,
        };
        for n in walk_block(&inner_body) {
            match &*n.k() {
                Kind::Index { obj, key: _ } => {
                    if let Kind::Index { obj: o2, key: k2 } = &*obj.k() {
                        if let Kind::Name { var: Some(vv), .. } = &*o2.k() {
                            if var_id(vv) == var_id(&objvar) {
                                if let Kind::Str(s) = &*k2.k() {
                                    if s.as_ref() == "_" {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
                Kind::Method(d) => {
                    let obj = &d.obj;
                    if let Kind::Name { var: Some(vv), .. } = &*obj.k() {
                        if var_id(vv) == var_id(&objvar) {
                            return true;
                        }
                    }
                }
                Kind::Call { func, .. } => {
                    if let Kind::Index { obj, .. } = &*func.k() {
                        if let Kind::Name { var: Some(vv), .. } = &*obj.k() {
                            if var_id(vv) == var_id(&objvar) {
                                return true;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        false
    }

    pub fn discover(&mut self) -> Res<()> {
        let args0 = match &self.roots.args {
            Value::Table(t) => t.clone(),
            _ => return Err(MvError::Lift("captured arguments missing".into())),
        };
        let n = args0
            .borrow()
            .hash
            .get(&PyKey::Str(Rc::from("n")))
            .and_then(num_as_i64)
            .unwrap_or(7);
        let mut a1 = Vec::new();
        for i in 1..=n {
            a1.push(
                hget(&args0, &Value::Num(Num::Int(Int128::from_i128(i as i128))))
                    .unwrap_or(Value::Nil),
            );
        }
        let la0 = match &self.loop_args0 {
            Value::Table(t) => t.clone(),
            _ => return Err(MvError::Lift("loop arguments missing".into())),
        };
        let ln = la0
            .borrow()
            .hash
            .get(&PyKey::Str(Rc::from("n")))
            .and_then(num_as_i64)
            .unwrap_or(0);
        let mut la = Vec::new();
        for i in 1..=ln {
            la.push(
                hget(&la0, &Value::Num(Num::Int(Int128::from_i128(i as i128))))
                    .unwrap_or(Value::Nil),
            );
        }
        let loop_fn = self.loop_fn.clone();
        let handler_ids = self.handler_ids.clone();
        let ds = DiscoverState::new(handler_ids);
        let mut decisions: Vec<bool> = Vec::new();
        self.discover_state = Some(ds);
        self.call_hook_active = true;
        self.index_hook_active = true;
        let mut state_inst1: Option<Value> = None;
        let mut state_htable: Option<Value> = None;
        let mut state_ilist: Option<Value> = None;
        let mut state_opfield: Option<Value> = None;
        let run_attempts = |eng: &mut Engine, decisions: &mut Vec<bool>| -> Res<Vec<DiscResult>> {
            let mut out = Vec::new();
            for _ in 0..8 {
                {
                    let ds = eng.discover_state.as_mut().unwrap();
                    ds.rec_ncalls = 0;
                    ds.rec_args1.clear();
                    ds.rec_args2.clear();
                    ds.rec_exitcall = None;
                    ds.fetch_key = None;
                }
                eng.ir = Vec::new();
                eng.decisions = decisions.clone();
                eng.dpos = 0;
                eng.new_points = Vec::new();
                eng.journal = Some(Vec::new());
                eng.gen += 1;
                let outcome = match eng.call(loop_fn.clone(), la.clone()) {
                    Ok(_) => DiscOutcome::Returned,
                    Err(MvError::PathEnd(kind)) => match kind.as_str() {
                        "second" => DiscOutcome::Second,
                        "exit" => DiscOutcome::Exit,
                        "loop" => DiscOutcome::Loop,
                        _ => DiscOutcome::Returned,
                    },
                    Err(MvError::ReturnEx(_)) => DiscOutcome::Returned,
                    Err(e) => return Err(e),
                };
                let journal = eng.journal.take();
                if let Some(j) = journal {
                    eng.rollback(&j)?;
                }
                let mut branches = Vec::new();
                for item in &eng.ir {
                    match item {
                        IrItem::Branch(c, d) => branches.push((c.clone(), *d)),
                        IrItem::Stat(st) | IrItem::Snap(Some(st)) => {
                            if let Kind::Assign { targets, exprs } = &*st.k() {
                                if targets.len() == 1 && !exprs.is_empty() {
                                    if let Kind::Name { var: Some(vv), .. } = &*targets[0].k() {
                                        eng.tempdefs.insert(var_id(vv), exprs[0].clone());
                                    }
                                }
                            }
                        }
                        IrItem::Snap(None) => {}
                    }
                }
                let (args1, args2, exitcall, fetch_key) = {
                    let ds = eng.discover_state.as_ref().unwrap();
                    (
                        ds.rec_args1.clone(),
                        ds.rec_args2.clone(),
                        ds.rec_exitcall.clone(),
                        ds.fetch_key.clone(),
                    )
                };
                out.push(DiscResult {
                    decisions: eng.decisions.clone(),
                    branches,
                    args1,
                    args2,
                    exitcall,
                    fetch_key,
                    outcome,
                });
                let mut d = eng.decisions.clone();
                while let Some(&false) = d.last() {
                    d.pop();
                }
                if d.is_empty() {
                    break;
                }
                let last = d.len() - 1;
                d[last] = false;
                *decisions = d;
            }
            Ok(out)
        };
        let res = run_attempts(self, &mut decisions);
        if let Some(ds) = &self.discover_state {
            state_inst1 = ds.inst1.clone();
            state_htable = ds.htable.clone();
            state_ilist = ds.ilist.clone();
            state_opfield = ds.opfield.clone();
        }
        self.call_hook_active = false;
        self.index_hook_active = false;
        self.discover_state = None;
        let results = res?;
        let inst1 = match state_inst1 {
            Some(i) => i,
            None => {
                return Err(MvError::Lift(
                    "cannot identify instruction / instruction list".into(),
                ))
            }
        };
        let ilist = match state_ilist {
            Some(i) => i,
            None => {
                return Err(MvError::Lift(
                    "cannot identify instruction / instruction list".into(),
                ))
            }
        };
        let mut inst_pos = None;
        for (i, vv) in a1.iter().enumerate() {
            if same_identity(vv, &inst1) {
                inst_pos = Some(i);
            }
        }
        let inst_pos = match inst_pos {
            Some(i) => i,
            None => {
                return Err(MvError::Lift(
                    "instruction is not a handler argument".into(),
                ))
            }
        };
        let opfield = PyKey::from_value(&state_opfield.clone().unwrap_or(Value::Nil));
        self.htable = state_htable.clone();
        let mut ilist_key = None;
        let mut ctx_pos_loop = 0usize;
        for (j, vv) in la.iter().enumerate() {
            if let Value::Table(t) = vv {
                let entries: Vec<(PyKey, Value)> = t.borrow().hash.items();
                for (k, x) in entries {
                    if same_identity(&x, &ilist) {
                        ctx_pos_loop = j;
                        ilist_key = Some(k);
                    }
                }
            }
        }
        let ilist_key = match ilist_key {
            Some(k) => k,
            None => {
                return Err(MvError::Lift(
                    "cannot locate instruction list in context".into(),
                ))
            }
        };
        let mut hparam_loop: HashMap<usize, usize> = HashMap::new();
        for (i, vv) in a1.iter().enumerate() {
            if i == inst_pos {
                continue;
            }
            if !matches!(vv, Value::Table(_)) {
                continue;
            }
            for (j, x) in la.iter().enumerate() {
                if same_identity(x, vv) {
                    hparam_loop.insert(i, j);
                }
            }
        }
        let mut ret_done = None;
        let mut ret_base = None;
        let mut ret_count = None;
        let mut ret_pc = None;
        let mut ret_top = None;
        let mut pc_pos = None;
        let mut top_pos = None;
        let mut fetch_off = 0i64;
        let mut pc_arg_off = 0i64;
        let mut exit_fn: Option<Value> = None;
        for r in &results {
            if r.outcome == DiscOutcome::Exit {
                if let Some((fn_, args)) = &r.exitcall {
                    for (cond0, d) in &r.branches {
                        let mut cond = cond0.clone();
                        loop {
                            let nxt = match &*cond.k() {
                                Kind::Name { var: Some(vv), .. } => {
                                    self.tempdefs.get(&var_id(vv)).cloned()
                                }
                                _ => None,
                            };
                            match nxt {
                                Some(n) => cond = n,
                                None => break,
                            }
                        }
                        let probe = {
                            let kk = cond.k();
                            match &*kk {
                                Kind::Name { var: Some(vv), .. } => {
                                    let b = vv.borrow();
                                    Some((b.kind.clone(), b.name.clone()))
                                }
                                _ => None,
                            }
                        };
                        if let Some((kind, name)) = probe {
                            if &*kind == "probe" && *d {
                                ret_done = int_name(&name);
                            }
                        };
                    }
                    let lins: Vec<Option<(i64, Vec<(String, i64)>)>> = args
                        .iter()
                        .map(|a| match a {
                            Value::Sym(s) => probe_lin(&s.e, &self.tempdefs),
                            Value::Lin(l) => {
                                let terms: Vec<(String, i64)> = l
                                    .terms
                                    .items()
                                    .map(|(_, (m, co))| (var_name(&m.var), *co))
                                    .collect();
                                Some((l.c, terms))
                            }
                            _ => None,
                        })
                        .collect();
                    let mut base_i = None;
                    for (idx, l) in lins.iter().enumerate() {
                        if let Some((c, terms)) = l {
                            if *c == 0 && terms.len() == 1 && terms[0].1 == 1 {
                                base_i = Some(idx);
                                break;
                            }
                        }
                    }
                    let base_i = match base_i {
                        Some(i) if i + 1 < args.len() => i,
                        _ => return Err(MvError::Lift("cannot decode return protocol".into())),
                    };
                    let bl = lins[base_i].as_ref().unwrap();
                    let ll = lins[base_i + 1].as_ref().unwrap();
                    let bname = bl.1[0].0.clone();
                    let rb = int_name(&bname)
                        .ok_or_else(|| MvError::Lift("cannot decode return protocol".into()))?;
                    ret_base = Some(rb);
                    let mut d: Vec<(String, i64)> = ll.1.clone();
                    if let Some(pos) = d.iter().position(|(n, _)| *n == bname) {
                        d[pos].1 -= 1;
                        if d[pos].1 == 0 {
                            d.remove(pos);
                        }
                    } else {
                        d.push((bname.clone(), -1));
                    }
                    if ll.0 != -1 || d.len() != 1 {
                        return Err(MvError::Lift("cannot decode return count".into()));
                    }
                    ret_count = int_name(&d[0].0);
                    exit_fn = Some(fn_.clone());
                }
            } else if r.outcome == DiscOutcome::Second {
                if !r.args2.is_empty() {
                    let a2 = &r.args2;
                    let fk = match &r.fetch_key {
                        Some(e) => probe_lin(e, &self.tempdefs),
                        None => None,
                    };
                    let fk = match fk {
                        Some(f) if f.1.len() == 1 => f,
                        _ => return Err(MvError::Lift("cannot decode fetch".into())),
                    };
                    let pname = fk.1[0].0.clone();
                    ret_pc = int_name(&pname);
                    fetch_off = fk.0;
                    for (idx, a) in a2.iter().enumerate() {
                        let l = match a {
                            Value::Sym(s) => probe_lin(&s.e, &self.tempdefs),
                            _ => None,
                        };
                        let l = match l {
                            Some(x) => x,
                            None => continue,
                        };
                        if l.1.len() == 1 && l.1[0].0 == pname && l.1[0].1 == 1 {
                            pc_pos = Some(idx);
                            pc_arg_off = l.0 - fk.0;
                        } else if l.1.len() == 1 && l.0 == 0 {
                            top_pos = Some(idx);
                            ret_top = int_name(&l.1[0].0);
                        }
                    }
                }
            }
        }
        if ret_done.is_none()
            || ret_base.is_none()
            || ret_count.is_none()
            || ret_pc.is_none()
            || pc_pos.is_none()
            || top_pos.is_none()
        {
            return Err(MvError::Lift("incomplete protocol".into()));
        }
        let pc_pos = pc_pos.unwrap();
        let top_pos = top_pos.unwrap();
        let init_top = a1.get(top_pos).cloned().unwrap_or(Value::Nil);
        let init_fetch = num_as_i64(&a1[pc_pos]).unwrap_or(0) - pc_arg_off;
        self.protocol = Some(Protocol {
            args1: a1,
            inst_pos,
            ilist,
            opfield,
            ilist_key,
            ctx_pos_loop,
            hparam_loop,
            ret_done: ret_done.unwrap(),
            ret_base: ret_base.unwrap(),
            ret_count: ret_count.unwrap(),
            ret_pc: ret_pc.unwrap(),
            ret_top: ret_top.unwrap(),
            pc_pos,
            top_pos,
            fetch_off,
            pc_arg_off,
            init_top,
            init_fetch,
            exit_fn,
        });
        Ok(())
    }

    pub fn rollback(&mut self, journal: &[JournalEntry]) -> Res<()> {
        let mut decodes: HashSet<u64> = HashSet::new();
        if self.new_vm {
            if let Some(p) = &self.protocol {
                let opf = p.opfield.clone();
                let htable = match &self.htable {
                    Some(Value::Table(t)) => t.clone(),
                    _ => return Ok(()),
                };
                for (t, k, old) in journal {
                    if *k == opf && !decodes.contains(&oid(&Value::Table(t.clone()))) {
                        let cur = t.borrow().hash.get(&opf).cloned().unwrap_or(Value::Nil);
                        let cur_ok = matches!(cur, Value::Num(_)) && hget(&htable, &cur).is_some();
                        let old_ok = matches!(old, Some(Value::Num(_)))
                            && hget(&htable, old.as_ref().unwrap()).is_some();
                        if cur_ok && !old_ok {
                            decodes.insert(oid(&Value::Table(t.clone())));
                        }
                    }
                }
            }
        }
        for (t, k, old) in journal.iter().rev() {
            if decodes.contains(&oid(&Value::Table(t.clone()))) {
                if let Some(p) = &self.protocol {
                    if *k == p.opfield {
                        continue;
                    }
                }
            }
            match old {
                None => {
                    t.borrow_mut().hash.remove(k);
                }
                Some(v) => {
                    t.borrow_mut().hash.set(k.clone(), v.clone());
                }
            }
        }
        Ok(())
    }

    pub fn rollback_symbolic(
        &mut self,
        journal: &[JournalEntry],
        keep_records: Option<&Rc<RefCell<HTable>>>,
    ) -> Res<()> {
        for (t, k, old) in journal.iter().rev() {
            let cur = t.borrow().hash.get(k).cloned().unwrap_or(Value::Nil);
            let mut replaced_table = match (keep_records, old, &cur) {
                (Some(keep), Some(Value::Table(oldt)), Value::Table(curt)) => {
                    !Rc::ptr_eq(keep, t) && !Rc::ptr_eq(oldt, curt)
                }
                _ => false,
            };
            if replaced_table {
                let oldt = match old {
                    Some(Value::Table(x)) => x.clone(),
                    _ => unreachable!(),
                };
                let vals: Vec<Value> = oldt.borrow().hash.values();
                let has12 = vals
                    .iter()
                    .any(|x| matches!(x, Value::Str(s) if s.chars().count() == 12));
                let has64 = vals
                    .iter()
                    .any(|x| matches!(x, Value::Str(s) if s.chars().count() >= 64));
                replaced_table = has12 && has64;
            }
            if matches!(cur, Value::Sym(_) | Value::SymMulti(_) | Value::Lin(_)) || replaced_table {
                match old {
                    None => {
                        t.borrow_mut().hash.remove(k);
                    }
                    Some(v) => {
                        t.borrow_mut().hash.set(k.clone(), v.clone());
                    }
                }
            }
        }
        Ok(())
    }

    pub fn new_frame(&mut self, closure: Value) -> FrameRef {
        self.frame_counter += 1;
        let n = self.frame_counter;
        let prefix = format!("F{}_", n);
        let regs = Rc::new(RefCell::new(RegFile::new()));
        let fr = Rc::new(RefCell::new(FrameData {
            n,
            prefix: prefix.clone(),
            closure,
            regs: regs.clone(),
            args_var: irvar(&format!("{}ARGS", prefix), "args", None, None),
            ctx: Value::Nil,
            loop_args: Vec::new(),
            entry_ir: Vec::new(),
            cfg: None,
            numparams: 0,
            uses_varargs: false,
            unit_temp_pools: HashMap::new(),
            new_vm: self.new_vm,
            regs_pos: 0,
            encrypted: false,
            hints: Rc::new(RefCell::new(HashMap::new())),
            node_for_ctx: None,
        }));
        {
            let mut r = regs.borrow_mut();
            r.frame = Some(fr.clone());
            r.prefix = prefix;
        }
        let args_var = irvar(&format!("F{}_ARGS", n), "args", Some(fr.clone()), None);
        fr.borrow_mut().args_var = args_var;
        fr
    }

    pub fn setup_frame(&mut self, closure: Value) -> Res<FrameRef> {
        let fr = self.new_frame(closure.clone());
        let args_var = fr.borrow().args_var.clone();
        self.call_hook_active = true;
        self.setup_active = true;
        self.setup_captured = None;
        self.ir = Vec::new();
        self.decisions = Vec::new();
        self.dpos = 0;
        self.new_points = Vec::new();
        self.current_frame = None;
        self.gen += 1;
        let setup_gen = self.gen;
        let call_res = self.call(
            closure.clone(),
            vec![Value::SymMulti(Rc::new(SymMulti {
                var: args_var.clone(),
                offset: 0,
            }))],
        );
        self.call_hook_active = false;
        self.setup_active = false;
        match call_res {
            Ok(_) => {}
            Err(MvError::PathEnd(_)) => {}
            Err(MvError::ReturnEx(_)) => {}
            Err(e) => return Err(e),
        }
        let captured = self.setup_captured.clone();
        let la = match captured {
            Some(v) => v,
            None => {
                return Err(MvError::Lift(
                    "VM wrapper did not reach the run loop".into(),
                ))
            }
        };
        fr.borrow_mut().loop_args = la.clone();
        let p = match &self.protocol {
            Some(p) => p,
            None => return Err(MvError::Lift("protocol not discovered".into())),
        };
        let ctx_pos = p.ctx_pos_loop;
        let ilist_key = p.ilist_key.clone();
        let ctx = la.get(ctx_pos).cloned().unwrap_or(Value::Nil);
        let _ilist = match &ctx {
            Value::Table(t) => t
                .borrow()
                .hash
                .get(&ilist_key)
                .cloned()
                .unwrap_or(Value::Nil),
            _ => Value::Nil,
        };
        fr.borrow_mut().ctx = ctx.clone();
        let mut regs_obj: Option<Rc<RefCell<HTable>>> = None;
        let mut regs_pos = 0i64;
        for (j, vv) in la.iter().enumerate() {
            if j == ctx_pos {
                continue;
            }
            if let Value::Table(t) = vv {
                let b = t.borrow();
                if b.fresh
                    && b.meta.is_none()
                    && b.tag.as_deref() == Some("create")
                    && b.born == setup_gen
                {
                    regs_obj = Some(t.clone());
                    regs_pos = j as i64;
                }
            }
        }
        let regs_obj = match regs_obj {
            Some(r) => r,
            None => return Err(MvError::Lift("cannot identify register table".into())),
        };
        fr.borrow_mut().regs_pos = regs_pos;
        let mut keys: Vec<i128> = {
            let b = regs_obj.borrow();
            b.hash
                .keys()
                .into_iter()
                .filter_map(|k| match k {
                    PyKey::Int(i) => Some(i),
                    _ => None,
                })
                .collect()
        };
        keys.sort();
        for k in keys {
            let vv = regs_obj
                .borrow()
                .hash
                .get(&PyKey::Int(k))
                .cloned()
                .unwrap_or(Value::Nil);
            let e = self.to_ir(&vv)?;
            let r = fr.borrow().regs.clone();
            let var = r.borrow_mut().var(k as i64);
            fr.borrow_mut()
                .entry_ir
                .push(Assign(vec![v(&var)], vec![e]));
            if let Value::Sym(s) = &vv {
                if let Kind::SelectN { var: sv, index } = &*s.e.k() {
                    if var_id(sv) == var_id(&args_var) {
                        let cur = fr.borrow().numparams;
                        fr.borrow_mut().numparams = cur.max(*index as usize);
                    }
                }
            }
        }
        if self.new_vm {
            self.decode_frame(&fr)?;
        }
        Ok(fr)
    }

    pub fn decode_frame(&mut self, fr: &FrameRef) -> Res<()> {
        let p = match &self.protocol {
            Some(p) => p,
            None => return Ok(()),
        };
        let opf = p.opfield.clone();
        let htable = match &self.htable {
            Some(Value::Table(t)) => Some(t.clone()),
            _ => None,
        };
        let ilist = {
            let la = fr.borrow().loop_args.clone();
            let ctx_pos = p.ctx_pos_loop;
            let key = p.ilist_key.clone();
            match la.get(ctx_pos) {
                Some(Value::Table(t)) => t.borrow().hash.get(&key).cloned(),
                _ => None,
            }
        };
        let ilist = match ilist {
            Some(Value::Table(t)) => t,
            _ => return Ok(()),
        };
        let mut encoded = 0;
        {
            let vals: Vec<Value> = match &htable {
                Some(_) => ilist.borrow().hash.values(),
                None => Vec::new(),
            };
            for inst in vals {
                if let Value::Table(it) = &inst {
                    let op = it.borrow().hash.get(&opf).cloned().unwrap_or(Value::Nil);
                    let ok = matches!(op, Value::Num(_))
                        && match &htable {
                            Some(h) => hget(h, &op).is_some(),
                            None => false,
                        };
                    if !ok {
                        encoded += 1;
                    }
                }
            }
        }
        if encoded == 0 {
            return Ok(());
        }
        let key = (oid(&Value::Table(ilist.clone())), oid(&fr.borrow().closure));
        if self.decode_swept.contains(&key) {
            return Ok(());
        }
        self.decode_swept.insert(key);
        let saved = SavedState::save(self);
        self.call_hook_active = false;
        self.index_hook_active = false;
        self.max_steps = DECODE_SWEEP_STEPS;
        self.steps = 0;
        self.max_ir = DECODE_SWEEP_STEPS;
        self.ir = Vec::new();
        self.temp_pool = Vec::new();
        let registered: Vec<Vec<u64>> = vec![
            self.closure_objs.keys().cloned().collect(),
            self.native_objs.keys().cloned().collect(),
            self.cff_objs.keys().cloned().collect(),
            self.closure_parent.keys().cloned().collect(),
        ];
        let pending_count = self.pending.len();
        let keyed_count = self.keyed_closures.len();
        let mut journal: Vec<JournalEntry> = Vec::new();
        self.journal = Some(Vec::new());
        let closure = fr.borrow().closure.clone();
        let _ = self.call(closure, Vec::new());
        if let Some(j) = self.journal.take() {
            journal = j;
        }
        self.rollback_symbolic(&journal, Some(&ilist))?;
        self.closure_objs.retain(|k, _| registered[0].contains(k));
        self.native_objs.retain(|k, _| registered[1].contains(k));
        self.cff_objs.retain(|k, _| registered[2].contains(k));
        self.closure_parent.retain(|k, _| registered[3].contains(k));
        self.pending.truncate(pending_count);
        self.keyed_closures.truncate(keyed_count);
        saved.restore(self);
        Ok(())
    }

    fn maybe_release_frame_runtime(&mut self, fr: &FrameRef) {
        if fr.borrow().encrypted || fr.borrow().cfg.is_none() {
            return;
        }
        if self.standins.iter().any(|(f, _, _)| Rc::ptr_eq(f, fr)) {
            return;
        }
        let mono_has_standin = self
            .mono_state
            .as_ref()
            .and_then(|b| b.downcast_ref::<crate::vm::enginemono::MonoState>())
            .map(|st| st.standins.iter().any(|s| Rc::ptr_eq(&s.0, fr)))
            .unwrap_or(false);
        if mono_has_standin {
            return;
        }
        let regs = fr.borrow().regs.clone();
        {
            let mut b = fr.borrow_mut();
            b.closure = Value::Nil;
            b.ctx = Value::Nil;
            b.loop_args.clear();
            b.loop_args.shrink_to_fit();
            b.entry_ir.clear();
            b.entry_ir.shrink_to_fit();
            b.unit_temp_pools.clear();
            b.unit_temp_pools.shrink_to_fit();
            b.hints = Rc::new(RefCell::new(HashMap::new()));
            b.node_for_ctx = None;
        }
        let mut r = regs.borrow_mut();
        r.cur.clear();
        r.cur.shrink_to_fit();
        r.known.clear();
        r.known.shrink_to_fit();
        r.multi = None;
        r.written.clear();
        r.written.shrink_to_fit();
        r.multi_created.clear();
        r.multi_created.shrink_to_fit();
        r.reads.clear();
        r.reads.shrink_to_fit();
        for v in r.vars.values() {
            v.borrow_mut().expr = None;
        }
    }

    pub fn lift(&mut self, closure: Value) -> Res<FrameRef> {
        let n = self.frames.len();
        match self._lift(closure) {
            Ok(fr) => {
                self.maybe_release_frame_runtime(&fr);
                Ok(fr)
            }
            Err(e) => {
                let tail: Vec<FrameRef> = self.frames.drain(n..).collect();
                for fr in tail {
                    if fr.borrow().cfg.is_none() {
                        let cid = oid(&fr.borrow().closure);
                        self.frame_of.remove(&cid);
                        self.dead_frames.push(fr);
                    }
                }
                Err(e)
            }
        }
    }

    fn _lift(&mut self, closure: Value) -> Res<FrameRef> {
        let fr = self.setup_frame(closure.clone())?;
        self.frames.push(fr.clone());
        self.frame_of.insert(oid(&closure), fr.clone());
        let p = self.protocol.as_ref().unwrap();
        let init_fetch = p.init_fetch;
        let init_top = p.init_top.clone();
        let hints: Rc<RefCell<HashMap<u64, HashMap<i64, Value>>>> =
            Rc::new(RefCell::new(HashMap::new()));
        self.hints = hints.clone();
        fr.borrow_mut().hints = hints.clone();
        let ctx = Rc::new(RefCell::new(LiftCtx {
            nodes: HashMap::new(),
            node_multis: HashMap::new(),
            node_tops: HashMap::new(),
            work: Vec::new(),
            hints: hints.clone(),
        }));
        fr.borrow_mut().node_for_ctx = Some(ctx.clone());
        let entry_block = {
            let ir = fr.borrow().entry_ir.clone();
            let first = self.node_for(&fr, &ctx, init_fetch, &init_top, &None, &HashMap::new())?;
            let b = new_block(fresh_copy_list(&ir));
            b.borrow_mut().term = Some(Term::Jump(first));
            b
        };
        self.drain_work(&fr, &ctx)?;
        let cfg = CFG::new(entry_block);
        fr.borrow_mut().cfg = Some(cfg.clone());
        Ok(fr)
    }

    pub fn node_for(
        &mut self,
        fr: &FrameRef,
        ctx: &Rc<RefCell<LiftCtx>>,
        fetch_index: i64,
        top: &Value,
        multi: &Option<(i64, Rc<SymMulti>)>,
        known: &HashMap<i64, Value>,
    ) -> Res<Block> {
        let ilist_empty = {
            let la = fr.borrow().loop_args.clone();
            let p = self.protocol.as_ref().unwrap();
            let key = p.ilist_key.clone();
            match la.get(p.ctx_pos_loop) {
                Some(Value::Table(t)) => match t.borrow().hash.get(&key).cloned() {
                    Some(Value::Table(it)) => it.borrow().hash.is_empty(),
                    _ => true,
                },
                _ => true,
            }
        };
        let has_inst = {
            let la = fr.borrow().loop_args.clone();
            let p = self.protocol.as_ref().unwrap();
            let key = p.ilist_key.clone();
            match la.get(p.ctx_pos_loop) {
                Some(Value::Table(t)) => match t.borrow().hash.get(&key).cloned() {
                    Some(Value::Table(it)) => it
                        .borrow()
                        .hash
                        .get(&PyKey::Int(fetch_index as i128))
                        .cloned()
                        .filter(|x| !x.is_nil())
                        .is_some(),
                    _ => false,
                },
                _ => false,
            }
        };
        let mut c = ctx.borrow_mut();
        if !has_inst {
            if ilist_empty {
                fr.borrow_mut().encrypted = true;
            }
            let key = NodeKey::End;
            if let Some(b) = c.nodes.get(&key) {
                return Ok(b.clone());
            }
            let b = new_block(Vec::new());
            b.borrow_mut().term = Some(Term::Exit);
            c.nodes.insert(key, b.clone());
            return Ok(b);
        }
        let nk = NodeKey::Pc(fetch_index, state_key(top), multi_key(multi));
        if let Some(b) = c.nodes.get(&nk) {
            let b = b.clone();
            let prior_top = c.node_tops.get(&nk).cloned().unwrap_or(Value::Nil);
            let prior_multi = c.node_multis.get(&nk).cloned().unwrap_or(None);
            drop(c);
            check_join_state(fetch_index, &prior_top, &prior_multi, top, multi)?;
            let mut hh = self.hints.borrow_mut();
            if let Some(h) = hh.get_mut(&b.borrow().id) {
                let keys: Vec<i64> = h.keys().cloned().collect();
                for k in keys {
                    let keep = match known.get(&k) {
                        Some(nv) => same_hint(h.get(&k).unwrap(), nv),
                        None => false,
                    };
                    if !keep {
                        h.remove(&k);
                    }
                }
            }
            return Ok(b);
        }
        let b = new_block(Vec::new());
        b.borrow_mut().tag = Some(format!("pc:{}", fetch_index).into());
        c.nodes.insert(nk.clone(), b.clone());
        c.node_multis.insert(nk.clone(), multi.clone());
        c.node_tops.insert(nk.clone(), top.clone());
        self.hints.borrow_mut().insert(b.borrow().id, known.clone());
        c.work
            .push((b.clone(), fetch_index, top.clone(), multi.clone()));
        Ok(b)
    }

    pub fn drain_work(&mut self, fr: &FrameRef, ctx: &Rc<RefCell<LiftCtx>>) -> Res<()> {
        loop {
            let item = {
                let mut c = ctx.borrow_mut();
                c.work.pop()
            };
            let (b, fetch, top, multi) = match item {
                Some(x) => x,
                None => break,
            };
            self.lift_unit(fr, &b, fetch, &top, &multi)?;
        }
        Ok(())
    }

    pub fn lift_all(&mut self) -> Res<FrameRef> {
        self.discover()?;
        let main = match &self.wrapper_fn {
            Some(m) => m.clone(),
            None => return Err(MvError::Lift("VM wrapper missing".into())),
        };
        self.main_closure = Some(main.clone());
        self.pending.push(main.clone());
        self.drain_pending()?;
        match self.frame_of.get(&oid(&main)) {
            Some(f) => Ok(f.clone()),
            None => Err(MvError::Lift("cannot lift the VM wrapper".into())),
        }
    }

    pub fn drain_pending(&mut self) -> Res<()> {
        while !self.pending.is_empty() {
            let c = self.pending.remove(0);
            if self.frame_of.contains_key(&oid(&c)) {
                continue;
            }
            self.lift(c)?;
        }
        Ok(())
    }

    pub fn resume_keyed(&mut self) -> Res<FrameRef> {
        let standins = std::mem::take(&mut self.standins);
        self.key_requests = Vec::new();
        for (fr, blk, args) in standins {
            blk.borrow_mut().stats = Vec::new();
            blk.borrow_mut().term = None;
            if fr.borrow().node_for_ctx.is_some() {
                self.hints = fr.borrow().hints.clone();
            }
            self.lift_unit(&fr, &blk, args.0, &args.1, &args.2)?;
            let ctx = { fr.borrow().node_for_ctx.clone() };
            if let Some(ctx) = ctx {
                self.drain_work(&fr, &ctx)?;
            }
        }
        let encrypted: Vec<FrameRef> = self
            .frames
            .iter()
            .filter(|f| f.borrow().encrypted)
            .cloned()
            .collect();
        for fr in encrypted {
            let clo = fr.borrow().closure.clone();
            self.frames.retain(|f| !Rc::ptr_eq(f, &fr));
            self.dead_frames.push(fr);
            self.frame_of.remove(&oid(&clo));
            self.lift(clo)?;
        }
        self.drain_pending()?;
        let main = self
            .main_closure
            .clone()
            .ok_or_else(|| MvError::Lift("no main closure".into()))?;
        match self.frame_of.get(&oid(&main)) {
            Some(f) => Ok(f.clone()),
            None => Err(MvError::Lift("main closure frame missing".into())),
        }
    }

    pub fn handler_args(&self, fr: &FrameRef, fetch_index: i64, top: &Value) -> Vec<Value> {
        let p = self.protocol.as_ref().unwrap();
        let n = p.args1.len();
        let mut args = vec![Value::Nil; n];
        let frb = fr.borrow();
        let regs = frb.regs.clone();
        let regs_pos = frb.regs_pos;
        for i in 0..n {
            if i == p.inst_pos {
                let la = frb.loop_args.clone();
                let key = p.ilist_key.clone();
                let ilist = match la.get(p.ctx_pos_loop) {
                    Some(Value::Table(t)) => t.borrow().hash.get(&key).cloned(),
                    _ => None,
                };
                let inst = match ilist {
                    Some(Value::Table(t)) => t
                        .borrow()
                        .hash
                        .get(&PyKey::Int(fetch_index as i128))
                        .cloned()
                        .unwrap_or(Value::Nil),
                    _ => Value::Nil,
                };
                args[i] = inst;
            } else if i == p.pc_pos {
                args[i] = Value::Num(Num::Int(Int128::from_i128(
                    fetch_index as i128 + p.pc_arg_off as i128,
                )));
            } else if i == p.top_pos {
                args[i] = top.clone();
            } else if let Some(j) = p.hparam_loop.get(&i) {
                if *j as i64 == regs_pos {
                    args[i] = Value::RegFile(regs.clone());
                } else {
                    args[i] = frb.loop_args.get(*j).cloned().unwrap_or(Value::Nil);
                }
            } else {
                args[i] = p.args1[i].clone();
            }
        }
        args
    }
}

pub fn fresh_copy_list(stats: &[Node]) -> Vec<Node> {
    stats.iter().map(fresh_copy).collect()
}

pub fn same_hint(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::ClosureHint(x), Value::ClosureHint(y)) => x == y,
        _ => raw_equal(a, b),
    }
}

pub fn check_join_state(
    pc: i64,
    prior_top: &Value,
    prior_multi: &Option<(i64, Rc<SymMulti>)>,
    top: &Value,
    multi: &Option<(i64, Rc<SymMulti>)>,
) -> Res<()> {
    if let (Some(m), Some(pm)) = (multi, prior_multi) {
        if !Rc::ptr_eq(&m.1.var, &pm.1.var) {
            return Err(MvError::Lift(format!(
                "pc {}: open result lists from different producers cannot be merged",
                pc
            )));
        }
    }
    if let (Value::Lin(a), Value::Lin(b)) = (top, prior_top) {
        let terms = |l: &Lin| -> HashSet<(u64, i64, i64)> {
            l.terms
                .values()
                .map(|(m, co)| (var_id(&m.var), m.offset, *co))
                .collect()
        };
        if a.c != b.c || terms(a) != terms(b) {
            return Err(MvError::Lift(format!(
                "pc {}: distinct open-result bounds cannot be merged",
                pc
            )));
        }
    }
    Ok(())
}

pub struct SavedState {
    pub ir: Vec<IrItem>,
    pub decisions: Vec<bool>,
    pub dpos: usize,
    pub new_points: Vec<usize>,
    pub temp_counter: usize,
    pub temp_pool: Vec<Var>,
    pub journal: Option<Vec<JournalEntry>>,
    pub current_frame: Option<FrameRef>,
    pub steps: usize,
    pub max_steps: usize,
    pub max_ir: usize,
    pub call_hook_active: bool,
    pub index_hook_active: bool,
    pub hints: Rc<RefCell<HashMap<u64, HashMap<i64, Value>>>>,
}

impl SavedState {
    pub fn save(e: &Engine) -> SavedState {
        SavedState {
            ir: std::mem::take(&mut Vec::new()),
            decisions: Vec::new(),
            dpos: e.dpos,
            new_points: Vec::new(),
            temp_counter: e.temp_counter,
            temp_pool: e.temp_pool.clone(),
            journal: e.journal.clone(),
            current_frame: e.current_frame.clone(),
            steps: e.steps,
            max_steps: e.max_steps,
            max_ir: e.max_ir,
            call_hook_active: e.call_hook_active,
            index_hook_active: e.index_hook_active,
            hints: e.hints.clone(),
        }
    }
    pub fn restore(self, e: &mut Engine) {
        e.dpos = self.dpos;
        e.temp_counter = self.temp_counter;
        e.temp_pool = self.temp_pool;
        e.journal = self.journal;
        e.current_frame = self.current_frame;
        e.steps = self.steps;
        e.max_steps = self.max_steps;
        e.max_ir = self.max_ir;
        e.call_hook_active = self.call_hook_active;
        e.index_hook_active = self.index_hook_active;
        e.hints = self.hints;
    }
}

// LeakD | leakd.fr
