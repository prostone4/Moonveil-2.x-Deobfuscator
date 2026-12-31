// By LeakD - leakd.fr

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Num;
use crate::ir::cfg::{Block, Term, CFG};
use crate::ir::var::{var_id, Var};
use crate::syntax::ast::{
    rewrite_expr, walk, BinOp, FalseE, FieldKind, Kind, Nil, Node, Number, String as AstString,
    TrueE,
};
use crate::vm::luaeval::{const_eval, truthy};
use crate::vm::value::{same_obj, Value};

#[derive(Clone)]
pub enum ConstVal {
    C(Value),
    #[allow(non_camel_case_types)]
    NAC,
}

impl std::fmt::Debug for ConstVal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConstVal::C(v) => write!(f, "C({})", crate::vm::value::display(v)),
            ConstVal::NAC => f.write_str("NAC"),
        }
    }
}

pub type State = HashMap<u64, ConstVal>;

pub fn same_const(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Bool(_), _) | (_, Value::Bool(_)) => false,
        (Value::Nil, Value::Nil) => true,
        (Value::Nil, _) | (_, Value::Nil) => false,
        (Value::Num(x), Value::Num(y)) => same_num(x, y),
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::Opaque(x), Value::Opaque(y)) => x == y,
        _ => same_obj(a, b),
    }
}

fn same_num(a: &Num, b: &Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x == y,
        (Num::Float(x), Num::Float(y)) => {
            if x.is_nan() && y.is_nan() {
                return true;
            }
            if *x == 0.0 && *y == 0.0 {
                return x.is_sign_negative() == y.is_sign_negative();
            }
            x == y
        }
        (Num::Int(x), Num::Float(y)) | (Num::Float(y), Num::Int(x)) => {
            int_float_eq((*x).to_i128(), *y)
        }
    }
}

fn int_float_eq(i: i128, f: f64) -> bool {
    if f.is_nan() {
        return false;
    }
    if i == 0 && f == 0.0 {
        return !f.is_sign_negative();
    }
    if !f.is_finite() || f.fract() != 0.0 {
        return false;
    }
    const TWO_POW_127: f64 = 1.701_411_834_604_692_3e38;
    if f >= TWO_POW_127 || f < -TWO_POW_127 {
        return false;
    }
    i == f as i128
}

pub fn meet(a: &ConstVal, b: &ConstVal) -> ConstVal {
    match (a, b) {
        (ConstVal::C(x), ConstVal::C(y)) => {
            if same_const(x, y) {
                a.clone()
            } else {
                ConstVal::NAC
            }
        }
        _ => ConstVal::NAC,
    }
}

pub fn state_eq(a: Option<&ConstVal>, b: Option<&ConstVal>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(ConstVal::NAC), Some(ConstVal::NAC)) => true,
        (Some(ConstVal::C(x)), Some(ConstVal::C(y))) => same_const(x, y),
        _ => false,
    }
}

pub fn is_multi(e: &Node) -> bool {
    matches!(
        &*e.k(),
        Kind::Call { .. } | Kind::Method { .. } | Kind::Vararg
    )
}

pub fn assigned_names_deep(stats: &[Node]) -> HashSet<u64> {
    let mut out = HashSet::new();
    for s in stats {
        for n in walk(s) {
            match &*n.k() {
                Kind::Assign { targets, .. } => {
                    for tg in targets.iter() {
                        if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                            out.insert(var_id(v));
                        }
                    }
                }
                Kind::CompoundAssign { target, .. } => {
                    if let Kind::Name { var: Some(v), .. } = &*target.k() {
                        out.insert(var_id(v));
                    }
                }
                Kind::Local(l) => {
                    if let Some(vs) = &l.vars {
                        for v in vs {
                            out.insert(var_id(v));
                        }
                    }
                }
                Kind::LocalFunction(l) => {
                    if let Some(vs) = &l.vars {
                        for v in vs {
                            out.insert(var_id(v));
                        }
                    }
                }
                Kind::NumFor(l) => {
                    if let Some(vs) = &l.vars {
                        for v in vs {
                            out.insert(var_id(v));
                        }
                    }
                }
                Kind::GenFor(l) => {
                    if let Some(vs) = &l.vars {
                        for v in vs {
                            out.insert(var_id(v));
                        }
                    }
                }
                Kind::FunctionStat { target, .. } => {
                    if let Kind::Name { var: Some(v), .. } = &*target.k() {
                        out.insert(var_id(v));
                    }
                }
                _ => {}
            }
        }
    }
    out
}

pub struct Sccp {
    pub tracked: HashSet<u64>,
    pub in_state: HashMap<u64, State>,
    pub exec_edges: HashSet<(u64, u64)>,
    pub reachable: HashSet<u64>,
}

impl Sccp {
    pub fn new(tracked: HashSet<u64>) -> Sccp {
        Sccp {
            tracked,
            in_state: HashMap::new(),
            exec_edges: HashSet::new(),
            reachable: HashSet::new(),
        }
    }

    pub fn lookup_in<'a>(&'a self, state: &'a State) -> impl FnMut(&Node) -> Res<Value> + 'a {
        move |n: &Node| {
            if let Kind::Name { var: Some(v), .. } = &*n.k() {
                let vid = var_id(v);
                if !self.tracked.contains(&vid) {
                    return Err(MvError::NotConst);
                }
                match state.get(&vid) {
                    Some(ConstVal::C(val)) => Ok(val.clone()),
                    _ => Err(MvError::NotConst),
                }
            } else {
                Err(MvError::NotConst)
            }
        }
    }

    pub fn ev(&self, e: &Node, state: &State) -> ConstVal {
        let mut lookup = self.lookup_in(state);
        match const_eval(e, &mut lookup) {
            Ok(v) => ConstVal::C(v),
            Err(_) => ConstVal::NAC,
        }
    }

    pub fn transfer_stat(&self, s: &Node, state: &mut State) {
        let tracked = &self.tracked;
        let k = s.k();
        match &*k {
            Kind::Local(l) => {
                let vs: &[Var] = l.vars.as_deref().unwrap_or(&[]);
                let vals = self.eval_list(&l.exprs, vs.len(), state);
                for (v, x) in vs.iter().zip(vals.into_iter()) {
                    let vid = var_id(v);
                    if tracked.contains(&vid) {
                        state.insert(vid, x);
                    }
                }
            }
            Kind::Assign { targets, exprs } => {
                let vals = self.eval_list(exprs, targets.len(), state);
                for (tg, x) in targets.iter().zip(vals.into_iter()) {
                    if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                        let vid = var_id(v);
                        if tracked.contains(&vid) {
                            state.insert(vid, x);
                        }
                    }
                }
            }
            Kind::CompoundAssign { op, target, expr } => {
                if let Kind::Name { var: Some(v), .. } = &*target.k() {
                    let vid = var_id(v);
                    if tracked.contains(&vid) {
                        let e = BinOp(op.as_str(), target.clone(), expr.clone());
                        let x = self.ev(&e, state);
                        state.insert(vid, x);
                    }
                }
            }
            Kind::CallStat { .. }
            | Kind::Return { .. }
            | Kind::Break
            | Kind::Continue
            | Kind::Comment { .. } => {}
            _ => {
                for v in assigned_names_deep(std::slice::from_ref(s)) {
                    if tracked.contains(&v) {
                        state.insert(v, ConstVal::NAC);
                    }
                }
            }
        }
    }

    pub fn eval_list(&self, exprs: &[Node], n: usize, state: &State) -> Vec<ConstVal> {
        let mut vals = Vec::new();
        let last = exprs.len().saturating_sub(1);
        for (i, e) in exprs.iter().enumerate() {
            if i == last && is_multi(e) {
                vals.push(ConstVal::NAC);
                while vals.len() < n {
                    vals.push(ConstVal::NAC);
                }
                break;
            }
            vals.push(self.ev(e, state));
        }
        while vals.len() < n {
            vals.push(ConstVal::C(Value::Nil));
        }
        vals
    }

    pub fn run(&mut self, cfg: &CFG) {
        let entry = cfg.entry.clone();
        let entry_id = entry.borrow().id;
        self.in_state.clear();
        self.exec_edges.clear();
        self.reachable.clear();
        self.in_state.insert(entry_id, State::new());
        let mut work: Vec<Block> = vec![entry];
        while let Some(b) = work.pop() {
            let bid = b.borrow().id;
            self.reachable.insert(bid);
            let mut st = self.in_state.get(&bid).cloned().unwrap_or_default();
            let stats = b.borrow().stats.clone();
            for s in &stats {
                self.transfer_stat(s, &mut st);
            }
            for succ in self.feasible_succs(&b, &st) {
                let sid = succ.borrow().id;
                self.exec_edges.insert((bid, sid));
                match self.in_state.get(&sid).cloned() {
                    None => {
                        self.in_state.insert(sid, st.clone());
                        work.push(succ);
                    }
                    Some(old) => {
                        let (new, changed) = merge_states(&old, &st);
                        if changed {
                            self.in_state.insert(sid, new);
                            work.push(succ);
                        }
                    }
                }
            }
        }
    }

    pub fn feasible_succs(&self, b: &Block, st: &State) -> Vec<Block> {
        match b.borrow().term.clone() {
            Some(Term::Jump(t)) => vec![t],
            Some(Term::Cond(cond, t, f)) => match self.ev(&cond, st) {
                ConstVal::NAC => vec![t, f],
                ConstVal::C(v) => {
                    if truthy(&v) {
                        vec![t]
                    } else {
                        vec![f]
                    }
                }
            },
            _ => vec![],
        }
    }

    pub fn apply(&mut self, cfg: &mut CFG, fold_consts: bool) {
        for b in cfg.blocks() {
            let id = b.borrow().id;
            if !self.reachable.contains(&id) {
                continue;
            }
            let mut st = self.in_state.get(&id).cloned().unwrap_or_default();
            let stats = b.borrow().stats.clone();
            for s in &stats {
                if fold_consts {
                    subst_stat(s, &st, &self.tracked, self);
                }
                self.transfer_stat(s, &mut st);
            }
            let term = b.borrow().term.clone();
            match term {
                Some(Term::Cond(cond, t, f)) => match self.ev(&cond, &st) {
                    ConstVal::C(v) => {
                        let next = if truthy(&v) { t } else { f };
                        b.borrow_mut().term = Some(Term::Jump(next));
                    }
                    ConstVal::NAC => {
                        if fold_consts {
                            let e = subst_expr(&cond, &st, &self.tracked, self);
                            b.borrow_mut().term = Some(Term::Cond(e, t, f));
                        }
                    }
                },
                Some(Term::Ret(exprs)) if fold_consts => {
                    let new: Vec<Node> = exprs
                        .iter()
                        .map(|x| subst_expr(x, &st, &self.tracked, self))
                        .collect();
                    b.borrow_mut().term = Some(Term::Ret(new));
                }
                _ => {}
            }
        }
        let _ = cfg.compute_preds();
    }
}

fn merge_states(old: &State, st: &State) -> (State, bool) {
    let (big, small) = if old.len() < st.len() {
        (st, old)
    } else {
        (old, st)
    };
    let mut new = old.clone();
    let mut changed = false;
    for (k, c) in small.iter() {
        let m = match big.get(k) {
            None => c.clone(),
            Some(a) => meet(a, c),
        };
        if !state_eq(old.get(k), Some(&m)) {
            changed = true;
        }
        new.insert(*k, m);
    }
    (new, changed)
}

fn const_value_node(v: &Value) -> Option<Node> {
    match v {
        Value::Nil => Some(Nil()),
        Value::Bool(true) => Some(TrueE()),
        Value::Bool(false) => Some(FalseE()),
        Value::Num(n) => Some(Number(*n)),
        Value::Str(s) => Some(AstString(s)),
        _ => None,
    }
}

// Coded by prostone

pub fn subst_expr(e: &Node, st: &State, tracked: &HashSet<u64>, _sccp: &Sccp) -> Node {
    let mut fn_ = |n: &Node| -> Option<Node> {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            let vid = var_id(v);
            if tracked.contains(&vid) {
                if let Some(ConstVal::C(val)) = st.get(&vid) {
                    if let Value::Str(s) = val {
                        if s.chars().count() > 200 {
                            return None;
                        }
                    }
                    return const_value_node(val);
                }
            }
        }
        None
    };
    rewrite_expr(e, &mut fn_)
}

pub fn subst_stat(s: &Node, st: &State, tracked: &HashSet<u64>, sccp: &Sccp) {
    enum Act {
        None,
        Local(Vec<Node>),
        Assign(Vec<Node>),
        Compound(Node),
        Call(Node),
    }
    let act = {
        let k = s.k();
        match &*k {
            Kind::Local(l) => Act::Local(
                l.exprs
                    .iter()
                    .map(|x| subst_expr(x, st, tracked, sccp))
                    .collect(),
            ),
            Kind::Assign { exprs, .. } => Act::Assign(
                exprs
                    .iter()
                    .map(|x| subst_expr(x, st, tracked, sccp))
                    .collect(),
            ),
            Kind::CompoundAssign { expr, .. } => Act::Compound(subst_expr(expr, st, tracked, sccp)),
            Kind::CallStat { call } => Act::Call(subst_expr(call, st, tracked, sccp)),
            _ => Act::None,
        }
    };
    match act {
        Act::None => {}
        Act::Local(exprs) => {
            if let Kind::Local(l) = &mut *s.km() {
                l.exprs = exprs;
            }
        }
        Act::Assign(exprs) => {
            if let Kind::Assign {
                targets,
                exprs: cur,
            } = &mut *s.km()
            {
                *cur = Rc::new(exprs);
                for tg in targets.iter() {
                    let pair = match &*tg.k() {
                        Kind::Index { obj, key } => Some((obj.clone(), key.clone())),
                        _ => None,
                    };
                    if let Some((obj, key)) = pair {
                        let new_obj = subst_expr(&obj, st, tracked, sccp);
                        let new_key = subst_expr(&key, st, tracked, sccp);
                        if let Kind::Index { obj, key } = &mut *tg.km() {
                            *obj = new_obj;
                            *key = new_key;
                        }
                    }
                }
            }
        }
        Act::Compound(expr) => {
            if let Kind::CompoundAssign { expr: cur, .. } = &mut *s.km() {
                *cur = expr;
            }
        }
        Act::Call(call) => {
            if let Kind::CallStat { call: cur } = &mut *s.km() {
                *cur = call;
            }
        }
    }
}

pub fn is_pure(e: &Node) -> bool {
    match &*e.k() {
        Kind::Number(_)
        | Kind::Str(_)
        | Kind::Nil
        | Kind::TrueE
        | Kind::FalseE
        | Kind::Name { .. }
        | Kind::Vararg
        | Kind::Function(_) => true,
        Kind::Paren { expr } => is_pure(expr),
        Kind::UnOp { op, operand } => *op == "not" && is_pure(operand),
        Kind::BinOp { op, left, right } => {
            if matches!(op.as_str(), "and" | "or" | "==" | "~=") {
                return is_pure(left) && is_pure(right);
            }
            if matches!(
                op.as_str(),
                "+" | "-" | "*" | "/" | "%" | "^" | "//" | "<" | "<=" | ">" | ">=" | ".."
            ) {
                return is_pure(left) && is_pure(right) && is_num_node(left) && is_num_node(right);
            }
            false
        }
        Kind::Table(fields) => fields
            .iter()
            .all(|crate::syntax::ast::Field(kind, key, value)| {
                (match key {
                    None => true,
                    Some(k) => *kind != FieldKind::Expr || is_pure(k),
                }) && is_pure(value)
            }),
        _ => false,
    }
}

fn is_num_node(n: &Node) -> bool {
    matches!(&*n.k(), Kind::Number(_) | Kind::Str(_))
}

pub fn reads_in_expr(e: &Node, out: &mut HashSet<u64>) {
    for n in walk(e) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            out.insert(var_id(v));
        }
    }
}

pub fn stat_uses_defs(s: &Node) -> (HashSet<u64>, HashSet<u64>) {
    let mut uses = HashSet::new();
    let mut defs = HashSet::new();
    match &*s.k() {
        Kind::Assign { targets, exprs } => {
            for e in exprs.iter() {
                reads_in_expr(e, &mut uses);
            }
            for tg in targets.iter() {
                match &*tg.k() {
                    Kind::Name { var: Some(v), .. } => {
                        defs.insert(var_id(v));
                    }
                    Kind::Name { var: None, .. } => {}
                    _ => reads_in_expr(tg, &mut uses),
                }
            }
        }
        Kind::Local(l) => {
            for e in &l.exprs {
                reads_in_expr(e, &mut uses);
            }
            if let Some(vs) = &l.vars {
                for v in vs {
                    defs.insert(var_id(v));
                }
            }
        }
        Kind::CompoundAssign { target, expr, .. } => {
            reads_in_expr(expr, &mut uses);
            reads_in_expr(target, &mut uses);
            if let Kind::Name { var: Some(v), .. } = &*target.k() {
                defs.insert(var_id(v));
            }
        }
        _ => {
            reads_in_expr(s, &mut uses);
        }
    }
    (uses, defs)
}

pub fn term_uses(b: &Block) -> HashSet<u64> {
    let mut out = HashSet::new();
    match b.borrow().term.clone() {
        Some(Term::Cond(cond, _, _)) => reads_in_expr(&cond, &mut out),
        Some(Term::Ret(exprs)) => {
            for e in &exprs {
                reads_in_expr(e, &mut out);
            }
        }
        _ => {}
    }
    out
}

pub fn liveness(
    cfg: &CFG,
    tracked: &HashSet<u64>,
) -> (HashMap<u64, HashSet<u64>>, HashMap<u64, HashSet<u64>>) {
    let blocks = cfg.blocks();
    let mut live_in: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut live_out: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut gen: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut kill: HashMap<u64, HashSet<u64>> = HashMap::new();
    for b in &blocks {
        let id = b.borrow().id;
        live_in.insert(id, HashSet::new());
        live_out.insert(id, HashSet::new());
        let stats = b.borrow().stats.clone();
        let mut live = term_uses(b);
        for s in stats.iter().rev() {
            let (uses, defs) = stat_uses_defs(s);
            for d in &defs {
                live.remove(d);
            }
            live.extend(uses);
        }
        let g: HashSet<u64> = live.into_iter().filter(|v| tracked.contains(v)).collect();
        gen.insert(id, g);
        let mut k = HashSet::new();
        for s in &stats {
            let (_, defs) = stat_uses_defs(s);
            k.extend(defs);
        }
        kill.insert(id, k);
    }
    let mut changed = true;
    while changed {
        changed = false;
        for b in blocks.iter().rev() {
            let id = b.borrow().id;
            let mut out: HashSet<u64> = HashSet::new();
            for s in b.borrow().succs() {
                let sid = s.borrow().id;
                if let Some(li) = live_in.get(&sid) {
                    out.extend(li.iter().copied());
                }
            }
            let mut inn = out.clone();
            if let Some(k) = kill.get(&id) {
                for d in k {
                    inn.remove(d);
                }
            }
            if let Some(g) = gen.get(&id) {
                inn.extend(g.iter().copied());
            }
            if out != *live_out.get(&id).unwrap_or(&HashSet::new())
                || inn != *live_in.get(&id).unwrap_or(&HashSet::new())
            {
                live_out.insert(id, out);
                live_in.insert(id, inn);
                changed = true;
            }
        }
    }
    (live_in, live_out)
}

pub fn dead_store_elim(cfg: &mut CFG, tracked: &HashSet<u64>) -> bool {
    enum Act {
        None,
        Drop,
        Assign(Vec<Node>, Vec<Node>),
    }
    let mut changed_any = false;
    loop {
        let (_live_in, live_out) = liveness(cfg, tracked);
        let mut changed = false;
        for b in cfg.blocks() {
            let term_use = term_uses(&b);
            let mut live: HashSet<u64> = match live_out.get(&b.borrow().id) {
                Some(s) => s.clone(),
                None => HashSet::new(),
            };
            live.extend(term_use);
            let stats = std::mem::take(&mut b.borrow_mut().stats);
            let mut new: Vec<Node> = Vec::new();
            for s in stats.into_iter().rev() {
                let act = {
                    let k = s.k();
                    match &*k {
                        Kind::Assign { targets, exprs } if targets.len() == exprs.len() => {
                            let mut keep_t = Vec::new();
                            let mut keep_e = Vec::new();
                            for (tg, e) in targets.iter().zip(exprs.iter()) {
                                let target_dead = match &*tg.k() {
                                    Kind::Name { var: Some(v), .. } => {
                                        let vid = var_id(v);
                                        tracked.contains(&vid) && !live.contains(&vid)
                                    }
                                    _ => false,
                                };
                                if target_dead && is_pure(e) {
                                    changed = true;
                                    continue;
                                }
                                keep_t.push(tg.clone());
                                keep_e.push(e.clone());
                            }
                            if keep_t.is_empty() {
                                Act::Drop
                            } else {
                                Act::Assign(keep_t, keep_e)
                            }
                        }
                        Kind::Local(l) if !l.exprs.is_empty() && l.exprs.len() == l.names.len() => {
                            let vs: &[Var] = l.vars.as_deref().unwrap_or(&[]);
                            if !vs.is_empty()
                                && vs.iter().all(|v| {
                                    let vid = var_id(v);
                                    tracked.contains(&vid) && !live.contains(&vid)
                                })
                                && l.exprs.iter().all(is_pure)
                            {
                                changed = true;
                                Act::Drop
                            } else {
                                Act::None
                            }
                        }
                        _ => Act::None,
                    }
                };
                match act {
                    Act::Drop => continue,
                    Act::Assign(targets, exprs) => {
                        if let Kind::Assign {
                            targets: t,
                            exprs: e,
                        } = &mut *s.km()
                        {
                            *t = Rc::new(targets);
                            *e = Rc::new(exprs);
                        }
                    }
                    Act::None => {}
                }
                let (uses, defs) = stat_uses_defs(&s);
                for d in &defs {
                    live.remove(d);
                }
                live.extend(uses);
                new.push(s);
            }
            new.reverse();
            b.borrow_mut().stats = new;
        }
        if !changed {
            break;
        }
        changed_any = true;
    }
    changed_any
}

fn func_matches(owner: Option<&Node>, func: Option<&Node>) -> bool {
    match (owner, func) {
        (None, None) => true,
        (Some(a), Some(b)) => std::rc::Rc::ptr_eq(a, b),
        _ => false,
    }
}

pub fn tracked_vars_for(func: Option<&Node>, cfg: &CFG) -> HashSet<u64> {
    let mut out = HashSet::new();
    for b in cfg.blocks() {
        let stats = b.borrow().stats.clone();
        for s in &stats {
            for n in walk(s) {
                if let Kind::Name { var: Some(v), .. } = &*n.k() {
                    let (captured, owner) = {
                        let d = v.borrow();
                        (d.captured, d.func.clone())
                    };
                    if !captured && func_matches(owner.as_ref(), func) {
                        out.insert(var_id(v));
                    }
                }
            }
        }
        let exprs: Vec<Node> = match b.borrow().term.clone() {
            Some(Term::Cond(cond, _, _)) => vec![cond],
            Some(Term::Ret(exprs)) => exprs,
            _ => vec![],
        };
        for e in &exprs {
            for n in walk(e) {
                if let Kind::Name { var: Some(v), .. } = &*n.k() {
                    let (captured, owner) = {
                        let d = v.borrow();
                        (d.captured, d.func.clone())
                    };
                    if !captured && (func_matches(owner.as_ref(), func) || owner.is_none()) {
                        out.insert(var_id(v));
                    }
                }
            }
        }
    }
    out
}

pub fn optimize<'a>(cfg: &mut CFG, func: impl Into<Option<&'a Node>>) {
    optimize_rounds(cfg, func, 4);
}

pub fn optimize_rounds<'a>(cfg: &mut CFG, func: impl Into<Option<&'a Node>>, rounds: usize) {
    let func = func.into();
    let tracked = tracked_vars_for(func, cfg);
    for _ in 0..rounds {
        let mut s = Sccp::new(tracked.clone());
        s.run(cfg);
        s.apply(cfg, true);
        cfg.simplify();
        let changed = dead_store_elim(cfg, &tracked);
        cfg.simplify();
        if !changed {
            break;
        }
    }
}

// Made by LeakD
