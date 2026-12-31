// LeakD - made by prostone

use std::cmp::Ordering;
use std::collections::HashSet;
use std::fmt;

use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::cfg::{block, Block, Term, CFG};
use crate::ir::var::{same_var, scope_var, var_id, Var};
use crate::syntax::ast::{expr_to_source, fresh_copy, walk, Assign, Kind, Local, Name, Node};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CFFError(pub String);

impl CFFError {
    pub fn new(msg: impl Into<String>) -> CFFError {
        CFFError(msg.into())
    }
}

impl fmt::Display for CFFError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for CFFError {}

impl From<CFFError> for crate::common::error::MvError {
    fn from(e: CFFError) -> crate::common::error::MvError {
        crate::common::error::MvError::Cff(e.0)
    }
}

pub const CMP_OPS: [&str; 6] = ["<", ">", "<=", ">=", "==", "~="];

fn is_cmp_op(op: &str) -> bool {
    CMP_OPS.contains(&op)
}

pub fn num(v: Num) -> Num {
    match v {
        Num::Float(f) if f.is_finite() && f.fract() == 0.0 && f.abs() < 9007199254740992.0 => {
            Num::Int(Int128::from_i128(f as i128))
        }
        other => other,
    }
}

const TWO_127: f64 = 170141183460469231731687303715884105728.0;

fn int_float_cmp(i: i128, f: f64) -> Option<Ordering> {
    if f.is_nan() {
        return None;
    }
    if f >= TWO_127 {
        return Some(Ordering::Less);
    }
    if f < -TWO_127 {
        return Some(Ordering::Greater);
    }
    let trunc = f.trunc();
    let ti = trunc as i128;
    match i.cmp(&ti) {
        Ordering::Equal => {
            let frac = f.fract();
            if frac > 0.0 {
                Some(Ordering::Less)
            } else if frac < 0.0 {
                Some(Ordering::Greater)
            } else {
                Some(Ordering::Equal)
            }
        }
        other => Some(other),
    }
}

fn num_partial_cmp(a: &Num, b: &Num) -> Option<Ordering> {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => Some(x.cmp(y)),
        (Num::Float(x), Num::Float(y)) => x.partial_cmp(y),
        (Num::Int(x), Num::Float(y)) => int_float_cmp((*x).to_i128(), *y),
        (Num::Float(x), Num::Int(y)) => int_float_cmp((*y).to_i128(), *x).map(Ordering::reverse),
    }
}

fn num_eq(a: &Num, b: &Num) -> bool {
    matches!(num_partial_cmp(a, b), Some(Ordering::Equal))
}

pub fn cmp(op: &str, a: &Num, b: &Num) -> bool {
    match op {
        "<" => matches!(num_partial_cmp(a, b), Some(Ordering::Less)),
        ">" => matches!(num_partial_cmp(a, b), Some(Ordering::Greater)),
        "<=" => matches!(
            num_partial_cmp(a, b),
            Some(Ordering::Less | Ordering::Equal)
        ),
        ">=" => matches!(
            num_partial_cmp(a, b),
            Some(Ordering::Greater | Ordering::Equal)
        ),
        "==" => num_eq(a, b),
        _ => !num_eq(a, b),
    }
}

#[derive(Clone)]
pub enum StateEval {
    Const(Num),
    Cond(Node, Box<StateEval>, Box<StateEval>),
}

impl fmt::Debug for StateEval {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            StateEval::Const(v) => write!(f, "Const({:?})", v),
            StateEval::Cond(..) => f.write_str("Cond(..)"),
        }
    }
}

pub fn is_state_cmp(e: &Node, svar: &Var) -> bool {
    let (left, right) = match &*e.k() {
        Kind::BinOp { op, left, right } if is_cmp_op(op.as_str()) => (left.clone(), right.clone()),
        _ => return false,
    };
    if let Kind::Name { var: Some(v), .. } = &*left.k() {
        if same_var(v, svar) && matches!(&*right.k(), Kind::Number(_)) {
            return true;
        }
    }
    if let Kind::Name { var: Some(v), .. } = &*right.k() {
        if same_var(v, svar) && matches!(&*left.k(), Kind::Number(_)) {
            return true;
        }
    }
    false
}

pub fn eval_cmp(e: &Node, _svar: &Var, v: &Num) -> bool {
    let (op, left, right) = match &*e.k() {
        Kind::BinOp { op, left, right } => (*op, left.clone(), right.clone()),
        _ => return false,
    };
    if matches!(&*left.k(), Kind::Name { .. }) {
        if let Kind::Number(n) = &*right.k() {
            return cmp(op.as_str(), v, &n.to_num());
        }
        return false;
    }
    if let Kind::Number(n) = &*left.k() {
        return cmp(op.as_str(), &n.to_num(), v);
    }
    false
}

pub fn is_dispatch(stats: &[Node], svar: &Var) -> bool {
    if stats.len() != 1 {
        return false;
    }
    match &*stats[0].k() {
        Kind::If(st) => st.tests.iter().all(|t| is_state_cmp(t, svar)),
        _ => false,
    }
}

pub fn find_leaf(stats: &[Node], svar: &Var, v: &Num) -> Vec<Node> {
    let mut stats: Vec<Node> = stats.to_vec();
    while is_dispatch(&stats, svar) {
        let (tests, blocks, orelse) = match &*stats[0].k() {
            Kind::If(st) => (st.tests.clone(), st.blocks.clone(), st.orelse.clone()),
            _ => break,
        };
        let mut found = false;
        for (t, b) in tests.iter().zip(blocks.iter()) {
            if eval_cmp(t, svar, v) {
                stats = b.clone();
                found = true;
                break;
            }
        }
        if !found {
            stats = orelse.unwrap_or_default();
        }
    }
    stats
}

fn add(x: &Num, y: &Num) -> Option<Num> {
    match (x, y) {
        (Num::Int(a), Num::Int(b)) => a.checked_add(*b).map(Num::Int),
        _ => Some(Num::Float(x.as_f64() + y.as_f64())),
    }
}

fn sub(x: &Num, y: &Num) -> Option<Num> {
    match (x, y) {
        (Num::Int(a), Num::Int(b)) => a.checked_sub(*b).map(Num::Int),
        _ => Some(Num::Float(x.as_f64() - y.as_f64())),
    }
}

fn mul(x: &Num, y: &Num) -> Option<Num> {
    match (x, y) {
        (Num::Int(a), Num::Int(b)) => a.checked_mul(*b).map(Num::Int),
        _ => Some(Num::Float(x.as_f64() * y.as_f64())),
    }
}

fn div(x: &Num, y: &Num) -> Option<Num> {
    if y.is_zero() {
        let xf = x.as_f64();
        return Some(Num::Float(if xf > 0.0 {
            f64::INFINITY
        } else if xf < 0.0 {
            f64::NEG_INFINITY
        } else {
            f64::NAN
        }));
    }
    Some(Num::Float(x.as_f64() / y.as_f64()))
}

fn floor_div_float(vx: f64, wx: f64) -> f64 {
    let m = vx % wx;
    let mut div = (vx - m) / wx;
    if m != 0.0 && ((wx < 0.0) != (m < 0.0)) {
        div -= 1.0;
    }
    let mut floordiv = div.floor();
    if div - floordiv > 0.5 {
        floordiv += 1.0;
    }
    floordiv
}

fn modulo(x: &Num, y: &Num) -> Option<Num> {
    match (x, y) {
        (Num::Int(a), Num::Int(b)) => {
            if *b == 0 {
                return None;
            }
            if *b == -1 {
                return Some(Num::Int(Int128::from_i128(0)));
            }
            let r0 = a.checked_rem(*b)?;
            let r = if r0 != 0 && ((r0 < 0) != (*b < 0)) {
                r0.checked_add(*b)?
            } else {
                r0
            };
            Some(Num::Int(r))
        }
        _ => {
            let vx = x.as_f64();
            let vy = y.as_f64();
            if vy == 0.0 {
                return None;
            }
            let floordiv = floor_div_float(vx, vy);
            Some(Num::Float(vx - floordiv * vy))
        }
    }
}

fn eval_binop(
    op: &str,
    left: &Node,
    right: &Node,
    svar: &Var,
    v: Option<&Num>,
) -> Option<StateEval> {
    if op == "or" {
        if let Kind::BinOp {
            op: lop,
            left: ll,
            right: lr,
        } = &*left.k()
        {
            if *lop == "and" {
                let a = eval_state(lr, svar, v);
                let b = eval_state(right, svar, v);
                if let (Some(a), Some(b)) = (a, b) {
                    if mentions_var(ll, svar) {
                        return None;
                    }
                    return Some(StateEval::Cond(ll.clone(), Box::new(a), Box::new(b)));
                }
                return None;
            }
        }
    }
    if matches!(op, "+" | "-" | "*" | "/" | "%") {
        let a = eval_state(left, svar, v);
        let b = eval_state(right, svar, v);
        let (Some(StateEval::Const(x)), Some(StateEval::Const(y))) = (a, b) else {
            return None;
        };
        let r = match op {
            "+" => add(&x, &y),
            "-" => sub(&x, &y),
            "*" => mul(&x, &y),
            "/" => div(&x, &y),
            _ => modulo(&x, &y),
        }?;
        return Some(StateEval::Const(num(r)));
    }
    None
}

pub fn eval_state(e: &Node, svar: &Var, v: Option<&Num>) -> Option<StateEval> {
    match &*e.k() {
        Kind::Paren { expr } => eval_state(expr, svar, v),
        Kind::Number(n) => Some(StateEval::Const(n.to_num())),
        Kind::TrueE => Some(StateEval::Const(Num::Int(Int128::from_i128(1)))),
        Kind::FalseE => Some(StateEval::Const(Num::Int(Int128::from_i128(0)))),
        Kind::Name { var: Some(var), .. } if same_var(var, svar) => v.map(|x| StateEval::Const(*x)),
        Kind::BinOp { op, left, right } => eval_binop(op.as_str(), left, right, svar, v),
        Kind::UnOp { op, operand } if *op == "-" => match eval_state(operand, svar, v)? {
            StateEval::Const(x) => Some(StateEval::Const(x.negate())),
            StateEval::Cond(..) => None,
        },
        _ => None,
    }
}

pub fn mentions_var(e: &Node, var: &Var) -> bool {
    walk(e).iter().any(|n| {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            same_var(v, var)
        } else {
            false
        }
    })
}

pub fn has_side_effects(e: &Node) -> bool {
    for n in walk(e) {
        match &*n.k() {
            Kind::Call { .. } | Kind::Method { .. } | Kind::Index { .. } | Kind::Function(_) => {
                return true
            }
            Kind::BinOp { .. } => {}
            _ => {}
        }
    }
    false
}

pub fn names_in(e: &Node) -> HashSet<u64> {
    let mut out = HashSet::new();
    for n in walk(e) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            out.insert(var_id(v));
        }
    }
    out
}

pub fn assigned_vars(stats: &[Node]) -> HashSet<u64> {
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
                _ => {}
            }
        }
    }
    out
}

pub fn mentions_var_stat(s: &Node, var: &Var) -> bool {
    mentions_var(s, var)
}

pub struct TempFactory {
    pub n: usize,
    pub func: Option<Node>,
}

impl TempFactory {
    pub fn new() -> TempFactory {
        TempFactory { n: 0, func: None }
    }

    pub fn with_func(func: Option<Node>) -> TempFactory {
        TempFactory { n: 0, func }
    }

    pub fn temp(&mut self) -> Var {
        self.n += 1;
        scope_var(&format!("__cond{}", self.n), "local", None)
    }
}

// leakd.fr

impl Default for TempFactory {
    fn default() -> TempFactory {
        TempFactory::new()
    }
}

#[derive(Clone)]
pub struct Detection {
    pub pre: Vec<Node>,
    pub svar: Var,
    pub init: (usize, usize),
    pub loop_body: Vec<Node>,
}

pub fn detect(func: &Node) -> Option<Detection> {
    let body = match &*func.k() {
        Kind::Function(f) => f.body.clone(),
        _ => return None,
    };
    if body.is_empty() {
        return None;
    }
    let last = body.last().unwrap().clone();
    let loop_body = match &*last.k() {
        Kind::Repeat { body: lb, cond } if matches!(&*cond.k(), Kind::FalseE) => {
            lb.as_ref().clone()
        }
        Kind::While { cond, body: lb } if matches!(&*cond.k(), Kind::TrueE) => lb.as_ref().clone(),
        _ => return None,
    };
    if loop_body.is_empty() {
        return None;
    }
    let first = match &*loop_body[0].k() {
        Kind::If(st) => st.tests.first().cloned(),
        _ => None,
    };
    let first = first?;
    let (_op, left, right) = match &*first.k() {
        Kind::BinOp { op, left, right } if is_cmp_op(op.as_str()) => {
            (*op, left.clone(), right.clone())
        }
        _ => return None,
    };
    let sname = if matches!(&*left.k(), Kind::Name { .. }) && matches!(&*right.k(), Kind::Number(_))
    {
        left
    } else if matches!(&*right.k(), Kind::Name { .. }) && matches!(&*left.k(), Kind::Number(_)) {
        right
    } else {
        return None;
    };
    let svar = match &*sname.k() {
        Kind::Name { var: Some(v), .. } => v.clone(),
        _ => return None,
    };
    if loop_body.len() != 1 {
        return None;
    }
    let pre: Vec<Node> = body[..body.len() - 1].to_vec();
    let mut init: Option<(usize, usize)> = None;
    for (i, s) in pre.iter().enumerate() {
        if let Kind::Assign { targets, .. } = &*s.k() {
            for (j, tg) in targets.iter().enumerate() {
                if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                    if same_var(v, &svar) {
                        init = Some((i, j));
                    }
                }
            }
        }
    }
    let init = init?;
    Some(Detection {
        pre,
        svar,
        init,
        loop_body,
    })
}

pub fn find_state_assign(stats: &[Node], svar: &Var) -> Result<Option<(usize, usize)>, CFFError> {
    let mut found = None;
    for (i, s) in stats.iter().enumerate() {
        if let Kind::Assign { targets, .. } = &*s.k() {
            for (j, tg) in targets.iter().enumerate() {
                if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                    if same_var(v, svar) {
                        if found.is_some() {
                            return Err(CFFError::new("multiple state assignments in one leaf"));
                        }
                        found = Some((i, j));
                    }
                }
            }
        }
    }
    Ok(found)
}

pub fn collect_conds(res: &StateEval, out: &mut Vec<Node>) {
    if let StateEval::Cond(c, a, b) = res {
        out.push(c.clone());
        collect_conds(a, out);
        collect_conds(b, out);
    }
}

pub fn hoist_conds(res: StateEval, out: &mut Vec<Node>, temps: &mut TempFactory) -> StateEval {
    match res {
        StateEval::Cond(c, a, b) => {
            let v = temps.temp();
            let name = crate::ir::var::var_name(&v);
            let n = Name(&name, Some(v.clone()));
            let loc = Local(vec![name], vec![c], None);
            if let Kind::Local(l) = &mut *loc.km() {
                l.vars = Some(vec![v.clone()]);
            }
            out.push(loc);
            v.borrow_mut().func = temps.func.clone();
            let a = hoist_conds(*a, out, temps);
            let b = hoist_conds(*b, out, temps);
            StateEval::Cond(n, Box::new(a), Box::new(b))
        }
        other => other,
    }
}

struct Builder<'a> {
    loop_body: Vec<Node>,
    svar: Var,
    temps: &'a mut TempFactory,
    nodes: Vec<(Num, Block)>,
    work: Vec<(Block, StateEval)>,
    func_id: u64,
}

impl<'a> Builder<'a> {
    fn build_leaf_block(
        &mut self,
        leaf: Vec<Node>,
        v: &Num,
    ) -> Result<(Block, Option<StateEval>), CFFError> {
        let stats: Vec<Node> = leaf.iter().map(fresh_copy).collect();

        if let Some(last) = stats.last().cloned() {
            if let Kind::Return { exprs } = &*last.k() {
                let exprs = exprs.clone();
                let head: Vec<Node> = stats[..stats.len() - 1].to_vec();
                for s in &head {
                    if mentions_var_stat(s, &self.svar) {
                        return Err(CFFError::new("state read in returning leaf"));
                    }
                }
                let blk = block(head);
                blk.borrow_mut().term = Some(Term::Ret(exprs));
                return Ok((blk, None));
            }
        }

        let pos = find_state_assign(&stats, &self.svar)?;
        let Some((i, j)) = pos else {
            if let Some(last) = stats.last() {
                if matches!(&*last.k(), Kind::Break) {
                    let head: Vec<Node> = stats[..stats.len() - 1].to_vec();
                    let blk = block(head);
                    blk.borrow_mut().term = Some(Term::Exit);
                    return Ok((blk, None));
                }
            }
            return Err(CFFError::new("leaf without state transition"));
        };

        let (all_targets, all_exprs) = match &*stats[i].k() {
            Kind::Assign { targets, exprs } => ((**targets).clone(), (**exprs).clone()),
            _ => return Err(CFFError::new("leaf without state transition")),
        };
        if all_targets.len() != all_exprs.len() {
            return Err(CFFError::new("state assignment with mismatched arity"));
        }
        let sexpr = all_exprs
            .get(j)
            .cloned()
            .ok_or_else(|| CFFError::new("state assignment with mismatched arity"))?;
        let res = eval_state(&sexpr, &self.svar, Some(v)).ok_or_else(|| {
            CFFError::new(format!(
                "cannot evaluate state expression {}",
                expr_to_source(&sexpr)
            ))
        })?;

        let trailing: Vec<Node> = stats[i + 1..].to_vec();
        for s in &trailing {
            if mentions_var_stat(s, &self.svar) {
                return Err(CFFError::new("state read after transition"));
            }
        }
        let mut targets = all_targets;
        targets.remove(j);
        let mut exprs = all_exprs;
        exprs.remove(j);
        for x in &exprs {
            if mentions_var(x, &self.svar) {
                return Err(CFFError::new("state read in parallel assignment"));
            }
        }
        for s in &stats[..i] {
            if mentions_var_stat(s, &self.svar) {
                return Err(CFFError::new("state read before transition"));
            }
        }
        let mut out: Vec<Node> = stats[..i].to_vec();
        let mut conds: Vec<Node> = Vec::new();
        collect_conds(&res, &mut conds);
        let mut later_stats: Vec<Node> = Vec::new();
        if !targets.is_empty() {
            later_stats.push(Assign(targets.clone(), exprs.clone()));
        }
        later_stats.extend(trailing.iter().cloned());
        let mut need_temp = false;
        if !conds.is_empty() && !later_stats.is_empty() {
            let touched = assigned_vars(&later_stats);
            for c in &conds {
                if has_side_effects(c) || !names_in(c).is_disjoint(&touched) {
                    need_temp = true;
                }
            }
        }
        let mut res = res;
        if need_temp && !conds.is_empty() {
            res = hoist_conds(res, &mut out, &mut *self.temps);
        }
        if !targets.is_empty() {
            out.push(Assign(targets, exprs));
        }
        out.extend(trailing);
        Ok((block(out), Some(res)))
    }

    fn get_node(&mut self, v: &Num) -> Result<Block, CFFError> {
        if let Some((_, b)) = self.nodes.iter().find(|(k, _)| num_eq(k, v)) {
            return Ok(b.clone());
        }
        let leaf = find_leaf(&self.loop_body, &self.svar, v);
        let (blk, res) = self.build_leaf_block(leaf, v)?;
        self.nodes.push((*v, blk.clone()));
        if let Some(res) = res {
            self.work.push((blk.clone(), res));
        }
        Ok(blk)
    }

    fn materialize(&mut self, res: &StateEval) -> Result<Term, CFFError> {
        match res {
            StateEval::Const(v) => Ok(Term::Jump(self.get_node(v)?)),
            StateEval::Cond(c, a, b) => {
                let ta = self.materialize_target(a)?;
                let tb = self.materialize_target(b)?;
                Ok(Term::Cond(c.clone(), ta, tb))
            }
        }
    }

    fn materialize_target(&mut self, res: &StateEval) -> Result<Block, CFFError> {
        if let StateEval::Const(v) = res {
            return self.get_node(v);
        }
        let nb = block(Vec::new());
        let term = self.materialize(res)?;
        nb.borrow_mut().term = Some(term);
        Ok(nb)
    }

    fn build(mut self, pre: Vec<Node>) -> Result<CFG, CFFError> {
        let pre: Vec<Node> = pre.iter().map(fresh_copy).collect();
        let pos = find_state_assign(&pre, &self.svar)?;
        let (i, j) = pos.ok_or_else(|| CFFError::new("missing initial state assignment"))?;
        let (all_targets, all_exprs) = match &*pre[i].k() {
            Kind::Assign { targets, exprs } => ((**targets).clone(), (**exprs).clone()),
            _ => return Err(CFFError::new("missing initial state assignment")),
        };
        let init_expr = all_exprs
            .get(j)
            .cloned()
            .ok_or_else(|| CFFError::new("state assignment with mismatched arity"))?;
        let start = match eval_state(&init_expr, &self.svar, None) {
            Some(StateEval::Const(v)) => v,
            _ => return Err(CFFError::new("non-constant initial state")),
        };
        let mut targets = all_targets;
        targets.remove(j);
        let mut exprs = all_exprs;
        exprs.remove(j);
        let mut entry_stats: Vec<Node> = pre[..i].to_vec();
        if !targets.is_empty() {
            entry_stats.push(Assign(targets, exprs));
        }
        entry_stats.extend(pre[i + 1..].iter().cloned());
        let entry = block(entry_stats);
        let target = self.get_node(&start)?;
        entry.borrow_mut().term = Some(Term::Jump(target));
        while let Some((blk, res)) = self.work.pop() {
            let term = self.materialize(&res)?;
            blk.borrow_mut().term = Some(term);
        }
        let mut cfg = CFG::new(entry);
        cfg.func = Some(self.func_id);
        Ok(cfg)
    }
}

pub fn unflatten(func: &Node, temps: Option<&mut TempFactory>) -> Result<Option<CFG>, CFFError> {
    let Some(d) = detect(func) else {
        return Ok(None);
    };
    let mut default_temps = TempFactory::with_func(Some(func.clone()));
    let temps: &mut TempFactory = match temps {
        Some(t) => t,
        None => &mut default_temps,
    };
    let builder = Builder {
        loop_body: d.loop_body,
        svar: d.svar,
        temps,
        nodes: Vec::new(),
        work: Vec::new(),
        func_id: func.id,
    };
    Ok(Some(builder.build(d.pre)?))
}

// leakd.fr - by prostone
