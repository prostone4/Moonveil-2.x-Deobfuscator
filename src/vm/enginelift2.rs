// LeakD - made by prostone

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::cfg::{block as new_block, Block, Term};
use crate::ir::var::{v, var_id, FrameRef, Var};
use crate::syntax::ast::*;
use crate::vm::engine::*;
use crate::vm::enginelift::*;
use crate::vm::luaeval::{const_eval, is_num, truthy};
use crate::vm::value::*;

fn list_eq_str(vals: &[Value], expected: &[&str]) -> bool {
    if vals.len() != expected.len() {
        return false;
    }
    for (v, e) in vals.iter().zip(expected.iter()) {
        match v {
            Value::Str(s) if s.as_ref() == *e => {}
            _ => return false,
        }
    }
    true
}

impl Engine {
    pub fn init_lifter(&mut self) -> Res<()> {
        let htable = match &self.roots.htable {
            Some(h) => h.clone(),
            None => return Err(MvError::Lift("cannot identify handler table".into())),
        };
        self.htable = Some(htable);
        let stack = match &self.roots.stack {
            Value::Table(t) => t.clone(),
            _ => return Err(MvError::Lift("cannot read the captured stack".into())),
        };
        let mut keys: Vec<i128> = {
            let b = stack.borrow();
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
        let mut frames: Vec<Value> = Vec::new();
        for k in &keys {
            let v = stack
                .borrow()
                .hash
                .get(&PyKey::Int(*k))
                .cloned()
                .unwrap_or(Value::Nil);
            frames.push(v);
        }
        if frames.is_empty() {
            return Err(MvError::Lift("empty captured stack".into()));
        }
        let frame_get = |f: &Value, key: i128| -> Option<Value> {
            if let Value::Table(t) = f {
                t.borrow().hash.get(&PyKey::Int(key)).cloned()
            } else {
                None
            }
        };
        let last = frames.last().unwrap().clone();
        let loop_fn = match frame_get(&last, 1) {
            Some(f) => f,
            None => return Err(MvError::Lift("run loop function missing".into())),
        };
        self.loop_args0 = frame_get(&last, 2).unwrap_or(Value::Nil);
        self.wrapper_fn = if frames.len() >= 2 {
            frame_get(&frames[frames.len() - 2], 1)
        } else {
            None
        };
        self.loop_elem = match &loop_fn {
            Value::Func(hf) => hf.borrow().elem.unwrap_or(0),
            _ => return Err(MvError::Lift("run loop is not a VM function".into())),
        };
        self.wrapper_elem = match &self.wrapper_fn {
            Some(Value::Func(hf)) => hf.borrow().elem,
            _ => None,
        };
        let mut handler_ids: HashSet<u64> = HashSet::new();
        let vals: Vec<Value> = self.objs.values().cloned().collect();
        for o in vals {
            if let Value::Func(hf) = &o {
                let b = hf.borrow();
                if b.kind != "elem" {
                    continue;
                }
                if b.elem == Some(self.loop_elem) {
                    continue;
                }
                if let Some(elem) = b.elem {
                    if let Some(el) = self.sample.elements.get((elem - 1) as usize) {
                        if let Some(fk) = crate::vm::vmdump::factory_kind(el) {
                            if fk == 7 || (self.new_vm && fk >= 8) {
                                handler_ids.insert(oid(&o));
                            }
                        }
                    }
                }
            }
        }
        self.handler_ids = handler_ids;
        self.loop_fn = loop_fn;
        self.closure_hook_active = true;
        self.key_probe_active = self.new_vm;
        self.frame_counter = 0;
        self.frames.clear();
        self.pending.clear();
        self.frame_of.clear();
        Ok(())
    }

    pub fn frame_ilist(&self, fr: &FrameRef) -> Option<Rc<RefCell<HTable>>> {
        let p = self.protocol.as_ref()?;
        let la = fr.borrow().loop_args.clone();
        match la.get(p.ctx_pos_loop) {
            Some(Value::Table(t)) => match t.borrow().hash.get(&p.ilist_key).cloned() {
                Some(Value::Table(it)) => Some(it),
                _ => None,
            },
            _ => None,
        }
    }

    fn frame_inst(&self, fr: &FrameRef, fetch: i64) -> Option<Value> {
        let ilist = self.frame_ilist(fr)?;
        let v = ilist.borrow().hash.get(&PyKey::Int(fetch as i128)).cloned();
        match v {
            Some(x) if !x.is_nil() => Some(x),
            _ => None,
        }
    }

    fn op_of(&self, inst: &Value) -> Value {
        let p = self.protocol.as_ref().unwrap();
        match inst {
            Value::Table(t) => t
                .borrow()
                .hash
                .get(&p.opfield)
                .cloned()
                .unwrap_or(Value::Nil),
            _ => Value::Nil,
        }
    }

    pub fn lift_unit(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        fetch_index: i64,
        top: &Value,
        multi: &Option<(i64, Rc<SymMulti>)>,
    ) -> Res<()> {
        let nst = self.standins.len();
        let res = self._lift_unit(fr, blk, fetch_index, top, multi);
        let keep = self.standins.len() != nst
            && self
                .standins
                .last()
                .map(|s| Rc::ptr_eq(&s.1, blk))
                .unwrap_or(false);
        if !keep {
            let id = blk.borrow().id;
            self.hints.borrow_mut().remove(&id);
        }
        res
    }

    fn _lift_unit(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        fetch_index: i64,
        top: &Value,
        multi: &Option<(i64, Rc<SymMulti>)>,
    ) -> Res<()> {
        let mut known = self
            .hints
            .borrow()
            .get(&blk.borrow().id)
            .cloned()
            .unwrap_or_default();
        let inst = self.frame_inst(fr, fetch_index);
        if let Some(Value::Table(it)) = &inst {
            let empty = it.borrow().hash.is_empty();
            if !empty {
                let op = self.op_of(&inst.clone().unwrap());
                let valid_op = matches!(op, Value::Num(_))
                    && match &self.htable {
                        Some(Value::Table(h)) => hget(h, &op).is_some(),
                        _ => false,
                    };
                let is_zero_record = if self.new_vm && valid_op {
                    false
                } else {
                    it.borrow().hash.values().into_iter().all(|v| match v {
                        Value::Num(Num::Int(i)) => i == 0,
                        _ => true,
                    })
                };
                if is_zero_record {
                    blk.borrow_mut().term = Some(Term::Exit);
                    return Ok(());
                }
            }
        }
        if self.new_vm {
            if let Some(Value::Table(_)) = &inst {
                let op = self.op_of(&inst.clone().unwrap());
                let valid = matches!(op, Value::Num(_))
                    && match &self.htable {
                        Some(Value::Table(h)) => hget(h, &op).is_some(),
                        _ => false,
                    };
                if !valid {
                    return Err(MvError::Lift(format!(
                        "pc {}: opcode {} is still encoded; cannot reconstruct this path",
                        fetch_index,
                        display(&op)
                    )));
                }
            }
        }
        let prefix = fr.borrow().prefix.clone();
        let keys = self.fox_keys.get(&(prefix.clone(), fetch_index)).cloned();
        if let Some(keys) = keys {
            for (k, v) in keys {
                known.insert(k, v);
            }
            self.keyed_unit = true;
            let steps = self.max_steps;
            self.max_steps = KEYED_LOAD_STEPS;
            let r = self
                .lift_unit2(fr, blk, fetch_index, top, multi, &known, true)
                .map_err(|e| match e {
                    MvError::KeyNeeded(_) => MvError::Lift(format!(
                        "pc {}: encrypted prototype does not decode with the evaluated key",
                        fetch_index
                    )),
                    other => other,
                });
            self.keyed_unit = false;
            self.max_steps = steps;
            return r;
        }
        if known.is_empty() {
            return match self.lift_unit2(fr, blk, fetch_index, top, multi, &known, false) {
                Ok(()) => Ok(()),
                Err(e) => self.handle_key_needed(fr, blk, fetch_index, top, multi, e),
            };
        }
        let saved = self.max_ir;
        self.max_ir = saved.min(HINTLESS_IR);
        let first = self.lift_unit2(fr, blk, fetch_index, top, multi, &known, false);
        self.max_ir = saved;
        let blew = match &first {
            Err(MvError::Unsupported(m)) => m.contains("symbolic blow-up") && saved > HINTLESS_IR,
            _ => false,
        };
        match first {
            Ok(()) => return Ok(()),
            Err(e @ MvError::KeyNeeded(_)) => {
                return self.handle_key_needed(fr, blk, fetch_index, top, multi, e)
            }
            Err(_) => {
                match self.lift_unit2(fr, blk, fetch_index, top, multi, &known, true) {
                    Ok(()) => return Ok(()),
                    Err(e @ MvError::KeyNeeded(_)) => {
                        return self.handle_key_needed(fr, blk, fetch_index, top, multi, e)
                    }
                    Err(e) => {
                        if !blew {
                            return self.handle_key_needed(fr, blk, fetch_index, top, multi, e);
                        }
                    }
                }
                return match self.lift_unit2(fr, blk, fetch_index, top, multi, &known, false) {
                    Ok(()) => Ok(()),
                    Err(e) => self.handle_key_needed(fr, blk, fetch_index, top, multi, e),
                };
            }
        }
    }

    fn handle_key_needed(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        fetch_index: i64,
        top: &Value,
        multi: &Option<(i64, Rc<SymMulti>)>,
        e: MvError,
    ) -> Res<()> {
        match e {
            MvError::KeyNeeded(regs) => {
                let rid = self.key_requests.len();
                let prefix = fr.borrow().prefix.clone();
                self.key_requests.push((prefix, fetch_index, regs.clone()));
                self.standins.push((
                    fr.clone(),
                    blk.clone(),
                    (fetch_index, top.clone(), multi.clone()),
                ));
                let r = fr.borrow().regs.clone();
                let mut args = vec![Number(Num::Int(Int128::from_i128(rid as i128)))];
                for reg in &regs {
                    let var = r.borrow_mut().var(*reg);
                    args.push(v(&var));
                }
                let stat = CallStat(Call(Name("__MV_FOXKEY", None), args));
                blk.borrow_mut().stats = vec![stat];
                blk.borrow_mut().term = Some(Term::Exit);
                Ok(())
            }
            other => Err(other),
        }
    }

    fn lift_unit2(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        fetch_index: i64,
        top: &Value,
        multi: &Option<(i64, Rc<SymMulti>)>,
        known: &HashMap<i64, Value>,
        use_hints: bool,
    ) -> Res<()> {
        let inst = match self.frame_inst(fr, fetch_index) {
            Some(i) => i,
            None => {
                return Err(MvError::Lift(format!(
                    "fetch out of range: {}",
                    fetch_index
                )))
            }
        };
        let op = self.op_of(&inst);
        let handler = match (&self.htable, &op) {
            (Some(Value::Table(h)), Value::Num(_)) => h
                .borrow()
                .hash
                .get(&PyKey::from_value(&op))
                .cloned()
                .filter(|x| !x.is_nil()),
            _ => None,
        };
        let handler = match handler {
            Some(h) => h,
            None => {
                return Err(MvError::Lift(format!(
                    "no handler for opcode {}",
                    display(&op)
                )))
            }
        };
        let mut paths: Vec<Path> = Vec::new();
        let mut decisions: Vec<bool> = Vec::new();
        let mut backtracks = 0usize;
        if self.new_vm {
            let pool = fr
                .borrow()
                .unit_temp_pools
                .get(&fetch_index)
                .cloned()
                .unwrap_or_default();
            self.temp_pool = pool;
        } else {
            self.temp_pool = Vec::new();
        }
        loop {
            self.ir = Vec::new();
            self.decisions = decisions.clone();
            self.dpos = 0;
            self.new_points = Vec::new();
            self.temp_counter = 0;
            self.journal = Some(Vec::new());
            self.gen += 1;
            self.current_frame = Some(fr.clone());
            self.steps = 0;
            {
                let regs = fr.borrow().regs.clone();
                let mut r = regs.borrow_mut();
                r.reset();
                r.multi = multi.clone();
                r.known = known.clone();
                r.use_hints = use_hints;
            }
            let args = self.handler_args(fr, fetch_index, top);
            let mut crash = false;
            let rets = match self.call(handler.clone(), args) {
                Ok(r) => r,
                Err(MvError::VmwIpe) => {
                    crash = true;
                    Vec::new()
                }
                Err(MvError::EnvKeyed(_)) => {
                    let regs = fr.borrow().regs.clone();
                    let mut read_keys: Vec<i64> = regs.borrow().reads.keys().cloned().collect();
                    read_keys.sort();
                    let journal = self.journal.take();
                    if let Some(j) = journal {
                        self.rollback(&j)?;
                    }
                    self.current_frame = None;
                    return Err(MvError::KeyNeeded(read_keys));
                }
                Err(e @ MvError::Unsupported(_))
                | Err(e @ MvError::Lua(_))
                | Err(e @ MvError::ErrorCall(_)) => {
                    self.current_frame = None;
                    let mut d = self.decisions.clone();
                    while let Some(&false) = d.last() {
                        d.pop();
                    }
                    if d.is_empty() || backtracks >= 32 {
                        let elem = match &handler {
                            Value::Func(hf) => hf.borrow().elem,
                            _ => None,
                        };
                        return Err(MvError::Lift(format!(
                            "pc {} op {} (elem {:?}): {}",
                            fetch_index,
                            display(&op),
                            elem,
                            e
                        )));
                    }
                    backtracks += 1;
                    let journal = self.journal.take();
                    if let Some(j) = journal {
                        self.rollback(&j)?;
                    }
                    let last = d.len() - 1;
                    d[last] = false;
                    decisions = d;
                    continue;
                }
                Err(e) => return Err(e),
            };
            if self.new_vm {
                let opfield = self.protocol.as_ref().unwrap().opfield.clone();
                let journal = self.journal.clone().unwrap_or_default();
                let ilist = self.frame_ilist(fr);
                let mut bad = false;
                for (table, key, _old) in &journal {
                    if *key == opfield {
                        let cur = table.borrow().hash.get(key).cloned().unwrap_or(Value::Nil);
                        if matches!(cur, Value::Sym(_) | Value::SymMulti(_) | Value::Lin(_)) {
                            if let Some(il) = &ilist {
                                let records: Vec<Value> = il.borrow().hash.values();
                                if records.iter().any(|rec| match rec {
                                    Value::Table(rt) => Rc::ptr_eq(rt, table),
                                    _ => false,
                                }) {
                                    bad = true;
                                }
                            }
                        }
                    }
                }
                if bad {
                    let journal = self.journal.take();
                    if let Some(j) = journal {
                        self.rollback(&j)?;
                    }
                    self.current_frame = None;
                    return Err(MvError::Lift(format!(
                        "pc {}: opcode decoding requires register hints",
                        fetch_index
                    )));
                }
            }
            let outcome = if self.new_vm && contradictory_branches(&self.ir) {
                Outcome::Exit
            } else if crash {
                Outcome::Crash
            } else {
                self.outcome(fr, &rets, Some(top), Some(multi))?
            };
            let mut ir: Vec<IrItem> = Vec::new();
            for item in self.ir.drain(..) {
                match item {
                    IrItem::Stat(s) => ir.push(IrItem::Stat(s)),
                    IrItem::Branch(c, d) => ir.push(IrItem::Branch(c, d)),
                    IrItem::Snap(Some(s)) => ir.push(IrItem::Stat(s)),
                    IrItem::Snap(None) => {}
                }
            }
            let outcome = match outcome {
                Outcome::Next {
                    pc,
                    top: t,
                    multi: m,
                    ..
                } => {
                    let stats: Vec<Node> = ir
                        .iter()
                        .filter_map(|x| match x {
                            IrItem::Stat(s) => Some(s.clone()),
                            _ => None,
                        })
                        .collect();
                    let nk = self.propagate_hints(fr, known, &stats)?;
                    Outcome::Next {
                        pc,
                        top: t,
                        multi: m,
                        nk,
                    }
                }
                other => other,
            };
            paths.push(Path {
                decisions: self.decisions.clone(),
                ir,
                outcome,
            });
            let journal = self.journal.take();
            let mut d = self.decisions.clone();
            while let Some(&false) = d.last() {
                d.pop();
            }
            if d.is_empty() {
                if paths.len() > 1 {
                    if let Some(j) = journal {
                        self.rollback(&j)?;
                    }
                    self.ir = Vec::new();
                    self.decisions = paths[0].decisions.clone();
                    self.dpos = 0;
                    self.gen += 1;
                    self.temp_counter = 0;
                    self.current_frame = Some(fr.clone());
                    self.steps = 0;
                    {
                        let regs = fr.borrow().regs.clone();
                        let mut r = regs.borrow_mut();
                        r.reset();
                        r.multi = multi.clone();
                        r.known = known.clone();
                        r.use_hints = use_hints;
                    }
                    if self.new_vm {
                        self.journal = Some(Vec::new());
                    }
                    let _ = self.call(handler.clone(), self.handler_args(fr, fetch_index, top));
                    if self.new_vm {
                        let j = self.journal.take().unwrap_or_default();
                        self.rollback_symbolic(&j, None)?;
                        self.journal = None;
                    }
                } else if self.new_vm {
                    if let Some(j) = journal {
                        self.rollback_symbolic(&j, None)?;
                    }
                }
                break;
            }
            if let Some(j) = journal {
                self.rollback(&j)?;
            }
            let last = d.len() - 1;
            d[last] = false;
            decisions = d;
        }
        self.current_frame = None;
        if self.new_vm {
            let pool = self.temp_pool.clone();
            fr.borrow_mut().unit_temp_pools.insert(fetch_index, pool);
        }
        self.build_tree(fr, blk, &paths)
    }

    fn outcome(
        &mut self,
        fr: &FrameRef,
        rets: &[Value],
        top_in: Option<&Value>,
        multi_in: Option<&Option<(i64, Rc<SymMulti>)>>,
    ) -> Res<Outcome> {
        let p = self.protocol.as_ref().unwrap();
        let r = |i: i64| -> Value { rets.get(i as usize).cloned().unwrap_or(Value::Nil) };
        let done = r(p.ret_done);
        if matches!(done, Value::Sym(_) | Value::SymMulti(_)) {
            return Err(MvError::Lift("symbolic done flag".into()));
        }
        let ret_base = p.ret_base;
        let ret_count = p.ret_count;
        let ret_pc = p.ret_pc;
        let ret_top = p.ret_top;
        let fetch_off = p.fetch_off;
        let init_top = p.init_top.clone();
        if truthy(&done) {
            let base = r(ret_base);
            let count = r(ret_count);
            if !is_num(&base) {
                return Err(MvError::Lift("symbolic return base".into()));
            }
            let base_i = match &base {
                Value::Num(Num::Int(i)) => (*i).to_i128() as i64,
                Value::Num(Num::Float(f)) => *f as i64,
                _ => 0,
            };
            let vals: Vec<Value> = match &count {
                Value::Num(Num::Int(c)) => {
                    if *c > 0 {
                        let regs = fr.borrow().regs.clone();
                        let hi = Value::Num(Num::Int(Int128::from_i128(
                            (base_i + (*c).to_i128() as i64 - 1) as i128,
                        )));
                        self.regs_range(
                            &regs,
                            &Value::Num(Num::Int(Int128::from_i128(base_i as i128))),
                            &hi,
                        )?
                    } else {
                        Vec::new()
                    }
                }
                Value::Num(Num::Float(f)) if f.fract() == 0.0 => {
                    let c = *f as i64;
                    let regs = fr.borrow().regs.clone();
                    let hi = Value::Num(Num::Int(Int128::from_i128((base_i + c - 1) as i128)));
                    self.regs_range(
                        &regs,
                        &Value::Num(Num::Int(Int128::from_i128(base_i as i128))),
                        &hi,
                    )?
                }
                Value::Lin(l) => {
                    let hi = lin_add(
                        l,
                        &Value::Num(Num::Int(Int128::from_i128(base_i as i128 - 1))),
                        1,
                    );
                    let regs = fr.borrow().regs.clone();
                    self.regs_range(
                        &regs,
                        &Value::Num(Num::Int(Int128::from_i128(base_i as i128))),
                        &hi,
                    )?
                }
                _ => return Err(MvError::Lift("symbolic return count".into())),
            };
            let mut exprs = Vec::new();
            let n = vals.len();
            for (i, vv) in vals.iter().enumerate() {
                if let Value::SymMulti(m) = vv {
                    if i == n - 1 {
                        exprs.push(multi_expr(m));
                        continue;
                    }
                }
                exprs.push(self.to_ir(vv)?);
            }
            return Ok(Outcome::Ret(exprs));
        }
        let pc = r(ret_pc);
        let top = r(ret_top);
        let pc_i = match &pc {
            Value::Num(Num::Int(i)) => Some((*i).to_i128() as i64),
            Value::Num(Num::Float(f)) if f.fract() == 0.0 => Some(*f as i64),
            _ => None,
        };
        let pc_i = match pc_i {
            Some(i) => i,
            None => {
                if self.new_vm {
                    return Err(MvError::Lift(format!(
                        "symbolic program counter: {}",
                        display(&pc)
                    )));
                }
                return Ok(Outcome::Exit);
            }
        };
        let mut multi = fr.borrow().regs.borrow().multi.clone();
        let consumed = fr.borrow().regs.borrow().consumed;
        let mut top_out = top.clone();
        if self.new_vm && consumed && multi.is_some() {
            top_out = init_top.clone();
            multi = None;
        }
        {
            let regs = fr.borrow().regs.clone();
            let b = regs.borrow();
            let produced_multi = b.written.iter().any(|w| matches!(w, WriteEntry::Multi(_)));
            let top_in_v = top_in.cloned().unwrap_or(Value::Nil);
            let same_top = same_identity(&top_out, &top_in_v)
                || (is_num(&top_out) && is_num(&top_in_v) && num_equal(&top_out, &top_in_v));
            let produced = produced_multi || (!same_top);
            if !produced {
                let multi_same = match (multi.as_ref(), multi_in) {
                    (Some(m), Some(Some(mi))) => m.0 == mi.0 && Rc::ptr_eq(&m.1, &mi.1),
                    (None, Some(None)) => true,
                    _ => false,
                };
                let mut pending =
                    multi_same && same_top && matches!(top_out, Value::Lin(_)) && !consumed;
                if self.new_vm && is_num(&top_out) && !same_identity(&top_out, &init_top) {
                    pending = true;
                }
                if !pending {
                    top_out = init_top.clone();
                    multi = None;
                }
            }
        }
        Ok(Outcome::Next {
            pc: pc_i + fetch_off,
            top: top_out,
            multi,
            nk: HashMap::new(),
        })
    }

    fn propagate_hints(
        &mut self,
        fr: &FrameRef,
        known: &HashMap<i64, Value>,
        ir: &[Node],
    ) -> Res<HashMap<i64, Value>> {
        let mut nk = known.clone();
        let regs = fr.borrow().regs.clone();
        let var_regs: Vec<(u64, i64)> = regs
            .borrow()
            .vars
            .iter()
            .map(|(k, v)| (var_id(v), *k))
            .collect();
        let regvars: HashMap<u64, i64> = var_regs.into_iter().collect();
        let mut temps: HashMap<u64, Option<Value>> = HashMap::new();
        let mut multis: HashMap<u64, Vec<Value>> = HashMap::new();
        let mut seen_open: HashSet<u64> = HashSet::new();
        let multi_created = regs.borrow().multi_created.clone();
        let new_vm = self.new_vm;
        for st in ir {
            let k = st.k();
            match &*k {
                Kind::MultiAssign { var, expr } => {
                    if new_vm {
                        if let Some(base) = multi_created.get(&var_id(var)) {
                            nk.retain(|kk, _| *kk < *base);
                            seen_open.insert(var_id(var));
                        }
                    }
                    if let Kind::Call { func, args } = &*expr.k() {
                        if args.is_empty() {
                            if let Kind::Name { var: Some(fv), .. } = &*func.k() {
                                let kk = regvars.get(&var_id(fv)).cloned();
                                let h = kk
                                    .and_then(|k2| nk.get(&k2).cloned())
                                    .or_else(|| temps.get(&var_id(fv)).cloned().flatten());
                                if let Some(Value::ClosureHint(key)) = h {
                                    if let Some(vals) = self.const_return(&key)? {
                                        multis.insert(var_id(var), vals);
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                Kind::Assign { targets, exprs } => {
                    if targets.len() != 1 || exprs.len() != 1 {
                        continue;
                    }
                    if !matches!(&*targets[0].k(), Kind::Name { .. }) {
                        continue;
                    }
                    let var = match &*targets[0].k() {
                        Kind::Name { var: Some(v), .. } => v.clone(),
                        _ => continue,
                    };
                    let mut ok = true;
                    let mut val: Value = Value::Nil;
                    {
                        let res = self.value_of_hint(fr, &regvars, &nk, &temps, &multis, &exprs[0]);
                        match res {
                            Ok(v) => {
                                let good = match &v {
                                    Value::Sym(_) | Value::SymMulti(_) | Value::Lin(_) => false,
                                    _ => true,
                                };
                                if good {
                                    val = v;
                                } else {
                                    ok = false;
                                }
                            }
                            Err(_) => ok = false,
                        }
                    }
                    let kk = regvars.get(&var_id(&var)).cloned();
                    if let Some(kk) = kk {
                        let in_frame = var
                            .borrow()
                            .frame
                            .as_ref()
                            .map(|f| Rc::ptr_eq(f, fr))
                            .unwrap_or(false);
                        if in_frame {
                            if ok {
                                nk.insert(kk, val);
                            } else {
                                nk.remove(&kk);
                            }
                        }
                    } else if ok {
                        temps.insert(var_id(&var), Some(val));
                    } else {
                        temps.remove(&var_id(&var));
                    }
                }
                _ => {}
            }
        }
        if new_vm {
            for (var, base) in multi_created.iter() {
                if !seen_open.contains(var) {
                    nk.retain(|k, _| *k < *base);
                }
            }
        }
        Ok(nk)
    }

    #[allow(clippy::too_many_arguments)]
    fn value_of_hint(
        &mut self,
        _fr: &FrameRef,
        regvars: &HashMap<u64, i64>,
        nk: &HashMap<i64, Value>,
        temps: &HashMap<u64, Option<Value>>,
        multis: &HashMap<u64, Vec<Value>>,
        e: &Node,
    ) -> Res<Value> {
        match &*e.k() {
            Kind::ClosureExpr(c) => {
                if let Some(k) = &c.proto {
                    return Ok(Value::ClosureHint(std::rc::Rc::new(k.clone())));
                }
            }
            Kind::SelectN { var, index } => {
                if let Some(vals) = multis.get(&var_id(var)) {
                    return Ok(vals
                        .get((*index - 1) as usize)
                        .cloned()
                        .unwrap_or(Value::Nil));
                }
            }
            Kind::Name { var: Some(var), .. } => {
                if let Some(k) = regvars.get(&var_id(var)) {
                    if let Some(x) = nk.get(k) {
                        if matches!(x, Value::ClosureHint(_)) {
                            return Ok(x.clone());
                        }
                    }
                }
                if let Some(v) = temps.get(&var_id(var)) {
                    return Ok(v.clone().unwrap_or(Value::Nil));
                }
            }
            _ => {}
        }
        let mut lookup = |n: &Node| -> Res<Value> {
            if let Kind::Name { var: Some(v), .. } = &*n.k() {
                if let Some(val) = temps.get(&var_id(v)) {
                    return Ok(val.clone().unwrap_or(Value::Nil));
                }
                if let Some(k) = regvars.get(&var_id(v)) {
                    if let Some(x) = nk.get(k) {
                        if is_plain(x) {
                            return Ok(x.clone());
                        }
                    }
                }
            }
            Err(MvError::NotConst)
        };
        const_eval(e, &mut lookup)
    }

    fn const_return(&mut self, key: &Key) -> Res<Option<Vec<Value>>> {
        if self.constret.contains_key(key) {
            return Ok(self.constret.get(key).cloned().unwrap_or(None));
        }
        self.constret.insert(key.clone(), None);
        let kid = match key {
            Key::Id(i) => *i,
            _ => return Ok(None),
        };
        let clo = match self.closure_objs.get(&kid) {
            Some(c) => c.clone(),
            None => return Ok(None),
        };
        let mut fr = self.frame_of.get(&kid).cloned();
        if fr.is_none() {
            let saved = CapturedState::capture(self);
            let r = self.lift(clo);
            saved.restore(self);
            fr = r.ok();
        }
        let fr = match fr {
            Some(f) => f,
            None => return Ok(None),
        };
        let cfg = match fr.borrow().cfg.clone() {
            Some(c) => c,
            None => return Ok(None),
        };
        let vals = self.eval_const_cfg(&cfg);
        self.constret.insert(key.clone(), vals.clone());
        Ok(vals)
    }

    fn eval_const_cfg(&mut self, cfg: &crate::ir::cfg::CFG) -> Option<Vec<Value>> {
        let mut env: HashMap<u64, Value> = HashMap::new();
        let mut b = cfg.entry.clone();
        let mut steps = 0;
        while steps < 2000 {
            steps += 1;
            let stats = b.borrow().stats.clone();
            for st in stats {
                let k = st.k();
                match &*k {
                    Kind::Close { .. } => continue,
                    Kind::Assign { targets, exprs } => {
                        if targets.len() != 1 || exprs.len() != 1 {
                            return None;
                        }
                        let var = match &*targets[0].k() {
                            Kind::Name { var: Some(v), .. } => v.clone(),
                            _ => return None,
                        };
                        let mut err = false;
                        let mut val = Value::Nil;
                        {
                            let mut lookup = |n: &Node| -> Res<Value> {
                                if let Kind::Name { var: Some(v), .. } = &*n.k() {
                                    if let Some(x) = env.get(&var_id(v)) {
                                        return Ok(x.clone());
                                    }
                                }
                                Err(MvError::NotConst)
                            };
                            match const_eval(&exprs[0], &mut lookup) {
                                Ok(v) => val = v,
                                Err(_) => err = true,
                            }
                        }
                        if err {
                            return None;
                        }
                        env.insert(var_id(&var), val);
                    }
                    _ => return None,
                }
            }
            let term = b.borrow().term.clone();
            match term {
                Some(Term::Jump(n)) => b = n,
                Some(Term::Cond(c, x, y)) => {
                    let mut err = false;
                    let mut cv = Value::Nil;
                    {
                        let mut lookup = |n: &Node| -> Res<Value> {
                            if let Kind::Name { var: Some(v), .. } = &*n.k() {
                                if let Some(val) = env.get(&var_id(v)) {
                                    return Ok(val.clone());
                                }
                            }
                            Err(MvError::NotConst)
                        };
                        match const_eval(&c, &mut lookup) {
                            Ok(v) => cv = v,
                            Err(_) => err = true,
                        }
                    }
                    if err {
                        return None;
                    }
                    b = if truthy(&cv) { x } else { y };
                }
                Some(Term::Ret(exprs)) => {
                    let mut out = Vec::new();
                    for e in exprs {
                        let mut err = false;
                        let mut val = Value::Nil;
                        {
                            let mut lookup = |n: &Node| -> Res<Value> {
                                if let Kind::Name { var: Some(v), .. } = &*n.k() {
                                    if let Some(x) = env.get(&var_id(v)) {
                                        return Ok(x.clone());
                                    }
                                }
                                Err(MvError::NotConst)
                            };
                            match const_eval(&e, &mut lookup) {
                                Ok(v) => val = v,
                                Err(_) => err = true,
                            }
                        }
                        if err {
                            return None;
                        }
                        out.push(val);
                    }
                    return Some(out);
                }
                _ => return Some(Vec::new()),
            }
        }
        None
    }

    fn build_tree(&mut self, fr: &FrameRef, blk: &Block, paths: &[Path]) -> Res<()> {
        let mut filled: HashSet<u64> = HashSet::new();
        for path in paths {
            let mut cur = blk.clone();
            let mut seg: Vec<Node> = Vec::new();
            for item in &path.ir {
                match item {
                    IrItem::Branch(cond, d) => {
                        let cond = fresh_copy(cond);
                        if !filled.contains(&cur.borrow().id) {
                            cur.borrow_mut().stats.extend(seg.drain(..));
                            filled.insert(cur.borrow().id);
                        }
                        seg.clear();
                        let term = cur.borrow().term.clone();
                        match term {
                            None => {
                                let tb = new_block(Vec::new());
                                let fb = new_block(Vec::new());
                                cur.borrow_mut().term =
                                    Some(Term::Cond(cond, tb.clone(), fb.clone()));
                                cur = if *d { tb } else { fb };
                            }
                            Some(Term::Cond(_, tb, fb)) => {
                                cur = if *d { tb } else { fb };
                            }
                            _ => return Err(MvError::Lift("inconsistent path tree".into())),
                        }
                    }
                    IrItem::Stat(s) => seg.push(fresh_copy(s)),
                    IrItem::Snap(Some(s)) => seg.push(fresh_copy(s)),
                    IrItem::Snap(None) => {}
                }
            }
            if !filled.contains(&cur.borrow().id) {
                cur.borrow_mut().stats.extend(seg.drain(..));
                filled.insert(cur.borrow().id);
            }
            if cur.borrow().term.is_none() {
                match &path.outcome {
                    Outcome::Ret(exprs) => {
                        let exprs: Vec<Node> = exprs.iter().map(fresh_copy).collect();
                        cur.borrow_mut().term = Some(Term::Ret(exprs));
                    }
                    Outcome::Exit => cur.borrow_mut().term = Some(Term::Exit),
                    Outcome::Error(msg) => {
                        let call = CallStat(Call(Name("error", None), vec![fresh_copy(msg)]));
                        cur.borrow_mut().stats.push(call);
                        cur.borrow_mut().term = Some(Term::Exit);
                    }
                    Outcome::Crash => {
                        cur.borrow_mut().stats.push(Return(vec![]));
                        cur.borrow_mut().term = Some(Term::Exit);
                    }
                    Outcome::Next { pc, top, multi, nk } => {
                        let ctx = match fr.borrow().node_for_ctx.clone() {
                            Some(c) => c,
                            None => return Err(MvError::Lift("lift context missing".into())),
                        };
                        let target = self.node_for(fr, &ctx, *pc, top, multi, nk)?;
                        cur.borrow_mut().term = Some(Term::Jump(target));
                    }
                }
            }
        }
        Ok(())
    }
}

// leakd.fr

fn num_equal(a: &Value, b: &Value) -> bool {
    crate::vm::luaeval::lua_eq(a, b)
}

pub fn contradictory_branches(ir: &[IrItem]) -> bool {
    let mut decisions: HashMap<u64, bool> = HashMap::new();
    for item in ir {
        match item {
            IrItem::Branch(condition, value) => {
                if let Kind::Name { var: Some(v), .. } = &*condition.k() {
                    let id = var_id(v);
                    if let Some(prev) = decisions.get(&id) {
                        if prev != value {
                            return true;
                        }
                    }
                    decisions.insert(id, *value);
                }
            }
            IrItem::Stat(st) | IrItem::Snap(Some(st)) => {
                let k = st.k();
                match &*k {
                    Kind::Assign { targets, exprs } => {
                        let calls = exprs.iter().any(|e| {
                            walk(e)
                                .iter()
                                .any(|n| matches!(&*n.k(), Kind::Call { .. } | Kind::Method { .. }))
                        }) || targets
                            .iter()
                            .any(|t| !matches!(&*t.k(), Kind::Name { .. }));
                        if calls {
                            decisions.clear();
                        }
                        for t in targets.iter() {
                            if let Kind::Name { var: Some(v), .. } = &*t.k() {
                                decisions.remove(&var_id(v));
                            }
                        }
                    }
                    Kind::MultiAssign { .. } | Kind::CallStat { .. } => decisions.clear(),
                    _ => {}
                }
            }
            IrItem::Snap(None) => {}
        }
    }
    false
}

pub struct CapturedState {
    ir: Vec<IrItem>,
    decisions: Vec<bool>,
    dpos: usize,
    new_points: Vec<usize>,
    temp_counter: usize,
    temp_pool: Vec<Var>,
    journal: Option<Vec<JournalEntry>>,
    current_frame: Option<FrameRef>,
    steps: usize,
    call_hook: bool,
    index_hook: bool,
    hints: Rc<RefCell<HashMap<u64, HashMap<i64, Value>>>>,
}

impl CapturedState {
    pub fn capture(e: &mut Engine) -> CapturedState {
        CapturedState {
            ir: std::mem::take(&mut e.ir),
            decisions: std::mem::take(&mut e.decisions),
            dpos: e.dpos,
            new_points: std::mem::take(&mut e.new_points),
            temp_counter: e.temp_counter,
            temp_pool: std::mem::take(&mut e.temp_pool),
            journal: e.journal.take(),
            current_frame: e.current_frame.take(),
            steps: e.steps,
            call_hook: e.call_hook_active,
            index_hook: e.index_hook_active,
            hints: e.hints.clone(),
        }
    }
    pub fn restore(self, e: &mut Engine) {
        e.ir = self.ir;
        e.decisions = self.decisions;
        e.dpos = self.dpos;
        e.new_points = self.new_points;
        e.temp_counter = self.temp_counter;
        e.temp_pool = self.temp_pool;
        e.journal = self.journal;
        e.current_frame = self.current_frame;
        e.steps = self.steps;
        e.call_hook_active = self.call_hook;
        e.index_hook_active = self.index_hook;
        e.hints = self.hints;
    }
}

impl Engine {
    pub fn native_unpack(&mut self, func: &Node, env: &PyDict<u64, Cell>) -> Option<NativeFn> {
        if let Some(cached) = self.unpack_cache.get(&func.id) {
            return cached.clone();
        }
        let (params, is_vararg, body, pvars) = {
            let k = func.k();
            match &*k {
                Kind::Function(f) => (
                    f.params.clone(),
                    f.is_vararg,
                    f.body.clone(),
                    f.pvars.clone().unwrap_or_default(),
                ),
                _ => return None,
            }
        };
        let mut impl_: Option<NativeFn> = None;
        if params.len() == 1 && !is_vararg && body.len() == 1 {
            if let Kind::Return { exprs } = &*body[0].k() {
                if exprs.len() == 1 {
                    if let Kind::Call { func: cf, args } = &*exprs[0].k() {
                        if args.len() == 3 && matches!(&*args[1].k(), Kind::Number(_)) {
                            let o = pvars.first().cloned();
                            let mut idx_keys = Vec::new();
                            let mut ok = true;
                            for a in [&args[0], &args[2]] {
                                match &*a.k() {
                                    Kind::Index { obj, key } => match (&*obj.k(), &*key.k()) {
                                        (Kind::Name { var: Some(v), .. }, Kind::Number(n)) => {
                                            match n.as_i128() {
                                                Some(kk) => match &o {
                                                    Some(ov) if var_id(ov) == var_id(v) => {
                                                        idx_keys.push(kk)
                                                    }
                                                    _ => {
                                                        ok = false;
                                                        break;
                                                    }
                                                },
                                                None => {
                                                    ok = false;
                                                    break;
                                                }
                                            }
                                        }
                                        _ => {
                                            ok = false;
                                            break;
                                        }
                                    },
                                    _ => {
                                        ok = false;
                                        break;
                                    }
                                }
                            }
                            if ok && idx_keys.len() == 2 {
                                if let Kind::Name { var: Some(fv), .. } = &*cf.k() {
                                    let cell = env.get(&var_id(fv));
                                    if let Some(c) = cell {
                                        let inner = cell_get(c);
                                        if let Value::Closure(inner_clo) = &inner {
                                            if self
                                                .native_unpack(&inner_clo.func, &inner_clo.env)
                                                .is_some()
                                            {
                                                let start = match &*args[1].k() {
                                                    Kind::Number(n) => n.as_i128().unwrap_or(0),
                                                    _ => 0,
                                                };
                                                impl_ = Some(NativeFn::Unpack {
                                                    k1: idx_keys[0],
                                                    start,
                                                    k2: idx_keys[1],
                                                });
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        } else if params.len() == 3 && !is_vararg {
            let has_index_assign = walk_block(&body).iter().any(|n| {
                if let Kind::Assign { targets, .. } = &*n.k() {
                    targets
                        .iter()
                        .any(|t| matches!(&*t.k(), Kind::Index { .. }))
                } else {
                    false
                }
            });
            if !has_index_assign {
                let saved = CapturedState::capture(self);
                self.unpack_cache.insert(func.id, None);
                self.ir = Vec::new();
                self.decisions = Vec::new();
                self.dpos = 0;
                self.new_points = Vec::new();
                self.journal = None;
                self.current_frame = None;
                self.call_hook_active = false;
                self.index_hook_active = false;
                let mut t = HTable::new(None, None);
                t.hash.set(PyKey::Int(1), Value::string("a"));
                t.hash.set(PyKey::Int(2), Value::string("b"));
                t.hash.set(PyKey::Int(3), Value::string("c"));
                let tv = Value::table(t);
                let r1 = self.run_function(
                    func,
                    env.clone(),
                    vec![tv.clone(), Value::int(1), Value::int(3)],
                );
                let r2 = self.run_function(
                    func,
                    env.clone(),
                    vec![tv.clone(), Value::int(2), Value::int(3)],
                );
                let r3 = self.run_function(
                    func,
                    env.clone(),
                    vec![tv.clone(), Value::int(3), Value::int(2)],
                );
                let ok = match (&r1, &r2, &r3) {
                    (Ok(a), Ok(b), Ok(c)) => {
                        list_eq_str(a, &["a", "b", "c"])
                            && list_eq_str(b, &["b", "c"])
                            && c.is_empty()
                    }
                    _ => false,
                } && self.ir.is_empty();
                saved.restore(self);
                if ok {
                    impl_ = Some(NativeFn::TableUnpack);
                }
            }
        }
        self.unpack_cache.insert(func.id, impl_.clone());
        impl_
    }

    pub fn native_helper(&mut self, el: &Node) -> Option<NativeFn> {
        if let Some(cached) = self.native_cache.get(&el.id) {
            return cached.clone();
        }
        let mut impl_ = None;
        let (params, is_vararg, body, pvars) = {
            let k = el.k();
            match &*k {
                Kind::Function(f) => (
                    f.params.clone(),
                    f.is_vararg,
                    f.body.clone(),
                    f.pvars.clone().unwrap_or_default(),
                ),
                _ => return None,
            }
        };
        if is_vararg && params.len() == 2 && pvars.len() >= 2 {
            if is_setlist(&body, &pvars[0], &pvars[1]) {
                impl_ = Some(NativeFn::StoreValues);
            }
        }
        self.native_cache.insert(el.id, impl_.clone());
        impl_
    }

    pub fn special_objfield(&mut self, name: &str, _fn: &Value) -> Option<NativeFn> {
        let el = match self.sample.fields.get(name) {
            Some(e) => e.clone(),
            None => return None,
        };
        if let Kind::Call { func, args } = &*el.k() {
            if args.is_empty() {
                if let Kind::Paren { expr } = &*func.k() {
                    if let Kind::Function(_) = &*expr.k() {
                        let iife = expr.clone();
                        let body = match &*iife.k() {
                            Kind::Function(f) => f.body.clone(),
                            _ => Vec::new(),
                        };
                        let ret = body.last().cloned();
                        if let Some(ret) = ret {
                            if let Kind::Return { exprs } = &*ret.k() {
                                if exprs.len() == 1 {
                                    if let Kind::Function(_) = &*exprs[0].k() {
                                        let inner = exprs[0].clone();
                                        let (ibody, iparams) = match &*inner.k() {
                                            Kind::Function(f) => (f.body.clone(), f.params.len()),
                                            _ => (Vec::new(), 0),
                                        };
                                        if iparams == 1 && ibody.len() == 1 {
                                            if let Kind::Return { exprs: re } = &*ibody[0].k() {
                                                if re.len() == 1 {
                                                    if let Kind::Call { args: ca, .. } = &*re[0].k()
                                                    {
                                                        if ca.len() == 3 {
                                                            let kk = |i: usize| -> Option<i128> {
                                                                match &*ca[i].k() {
                                                                    Kind::Index { key, .. } => {
                                                                        match &*key.k() {
                                                                            Kind::Number(n) => {
                                                                                n.as_i128()
                                                                            }
                                                                            _ => None,
                                                                        }
                                                                    }
                                                                    _ => None,
                                                                }
                                                            };
                                                            if let (Some(k1), Some(k2)) =
                                                                (kk(0), kk(2))
                                                            {
                                                                let start = match &*ca[1].k() {
                                                                    Kind::Number(n) => {
                                                                        n.as_i128()?
                                                                    }
                                                                    _ => return None,
                                                                };
                                                                return Some(NativeFn::Unpack {
                                                                    k1,
                                                                    start,
                                                                    k2,
                                                                });
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if let Ok(vals) =
                                            self.run_function(&iife, PyDict::new(), Vec::new())
                                        {
                                            if let Some(clo) = vals.first().cloned() {
                                                return Some(NativeFn::CallClosure(clo));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        None
    }
}

fn is_setlist(body: &[Node], t: &Var, k: &Var) -> bool {
    let has_select = walk_block(body).iter().any(|n| {
        if let Kind::Call { func, .. } = &*n.k() {
            matches!(&*func.k(), Kind::Name { name, var: None } if &**name == "select")
        } else {
            false
        }
    });
    let mut stores: Vec<Node> = Vec::new();
    for n in walk_block(body) {
        if let Kind::Assign { targets, .. } = &*n.k() {
            if targets.len() == 1 {
                if let Kind::Index { obj, .. } = &*targets[0].k() {
                    if let Kind::Name { var: Some(ov), .. } = &*obj.k() {
                        if var_id(ov) == var_id(t) {
                            stores.push(n.clone());
                        }
                    }
                }
            }
        }
    }
    if !has_select || stores.len() != 1 {
        return false;
    }
    let key_ok = {
        let st = &stores[0];
        if let Kind::Assign { targets, .. } = &*st.k() {
            if let Kind::Index { key, .. } = &*targets[0].k() {
                walk(key).iter().any(|n| {
                    matches!(&*n.k(), Kind::Name { var: Some(v), .. } if var_id(v) == var_id(k))
                })
            } else {
                false
            }
        } else {
            false
        }
    };
    key_ok
}

// leakd.fr - by prostone
