// Coded by prostone

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::MvError;
use crate::common::py::{py_repr_float, Num};
use crate::decompile::decomp::Func;
use crate::decompile::decomp_util::{
    expr_vars, rewrite_block, rewrite_stat_ir, rewrite_term, stat_defs, stat_exprs, term_exprs,
};
use crate::ir::cfg::{Block, BlockData, Term};
use crate::ir::dataflow::{Analysis, AnalysisFunc, CapKey, DefKind, DefRef, OrderedMap, UpdCache};
use crate::ir::var::{var_id, var_name, FuncRef, Var};
use crate::syntax::ast::{self, FieldKind, IfExprData, Key, Kind, Node};
use crate::vm::luaeval::{const_eval, truthy};
use crate::vm::value::Value;

pub fn is_const(e: &Node) -> bool {
    matches!(
        &*e.k(),
        Kind::Number(_) | Kind::Str(_) | Kind::Nil | Kind::TrueE | Kind::FalseE
    )
}

#[derive(Clone, Debug)]
pub enum ConstKey {
    Num {
        value: Option<f64>,
        zero_neg: Option<bool>,
    },
    Str(String),
    Kind(&'static str),
}

impl PartialEq for ConstKey {
    fn eq(&self, other: &ConstKey) -> bool {
        match (self, other) {
            (
                ConstKey::Num {
                    value: a,
                    zero_neg: za,
                },
                ConstKey::Num {
                    value: b,
                    zero_neg: zb,
                },
            ) => {
                if za != zb {
                    return false;
                }
                match (a, b) {
                    (None, None) => true,
                    (Some(x), Some(y)) => x == y,
                    _ => false,
                }
            }
            (ConstKey::Str(a), ConstKey::Str(b)) => a == b,
            (ConstKey::Kind(a), ConstKey::Kind(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for ConstKey {}

pub fn const_key(e: &Node) -> ConstKey {
    match &*e.k() {
        Kind::Number(n) => {
            let f = n.as_f64();
            let value = if f.is_nan() { None } else { Some(f) };
            let zero_neg = if n.is_zero() {
                Some(f.is_sign_negative())
            } else {
                None
            };
            ConstKey::Num { value, zero_neg }
        }
        Kind::Str(s) => ConstKey::Str(s.to_string()),
        Kind::Nil => ConstKey::Kind("Nil"),
        Kind::TrueE => ConstKey::Kind("TrueE"),
        Kind::FalseE => ConstKey::Kind("FalseE"),
        _ => ConstKey::Kind("?"),
    }
}

#[derive(Default)]
pub struct Eff {
    pub calls: bool,
    pub reads: bool,
    pub meta: bool,
    pub locals: HashSet<u64>,
}

pub const META_BINOPS: &[&str] = &[
    "+", "-", "*", "/", "%", "^", "//", "..", "<", "<=", ">", ">=",
];

pub fn is_meta_op(n: &Node) -> bool {
    match &*n.k() {
        Kind::BinOp { op, left, right } => {
            META_BINOPS.contains(&op.as_str()) && !(is_const(left) && is_const(right))
        }
        Kind::UnOp { op, operand } => (*op == "-" || *op == "#") && !is_const(operand),
        _ => false,
    }
}

pub fn effects(e: &Node, local: &HashSet<u64>, captured: &HashSet<u64>) -> Eff {
    let mut ef = Eff::default();
    let mut stack = vec![e.clone()];
    while let Some(n) = stack.pop() {
        let k = n.k();
        match &*k {
            Kind::Call { .. } | Kind::Method { .. } => ef.calls = true,
            Kind::Index { .. } => ef.reads = true,
            Kind::Name { var, .. } => match var {
                None => ef.reads = true,
                Some(v) => {
                    let vid = var_id(v);
                    if local.contains(&vid) && !captured.contains(&vid) {
                        ef.locals.insert(vid);
                    } else {
                        ef.reads = true;
                    }
                }
            },
            Kind::MultiRef { .. } | Kind::SetListMulti { .. } => ef.calls = true,
            Kind::Function(_) | Kind::ClosureExpr(_) => continue,
            _ => {}
        }
        if is_meta_op(&n) {
            ef.meta = true;
        }
        let kids = k.children();
        stack.extend(kids);
    }
    ef
}

pub fn eval_order(e: &Node, out: &mut Vec<(Node, bool)>, cond: bool) {
    let k = e.k();
    match &*k {
        Kind::Call { func, args } => {
            eval_order(func, out, cond);
            for a in args.iter() {
                eval_order(a, out, cond);
            }
            out.push((e.clone(), cond));
        }
        Kind::Method(d) => {
            eval_order(&d.obj, out, cond);
            for a in d.args.iter() {
                eval_order(a, out, cond);
            }
            out.push((e.clone(), cond));
        }
        Kind::Index { obj, key } => {
            eval_order(obj, out, cond);
            eval_order(key, out, cond);
            out.push((e.clone(), cond));
        }
        Kind::BinOp { op, left, right } => {
            eval_order(left, out, cond);
            eval_order(right, out, cond || *op == "and" || *op == "or");
            out.push((e.clone(), cond));
        }
        Kind::UnOp { operand, .. } => {
            eval_order(operand, out, cond);
            out.push((e.clone(), cond));
        }
        Kind::Paren { expr } => eval_order(expr, out, cond),
        Kind::Table(fields) => {
            for ast::Field(kind, key, value) in fields {
                if *kind == FieldKind::Expr {
                    if let Some(key) = key {
                        eval_order(key, out, cond);
                    }
                }
                eval_order(value, out, cond);
            }
            out.push((e.clone(), cond));
        }
        Kind::IfExpr(d) => {
            let IfExprData {
                conds,
                values,
                orelse,
            } = &**d;
            for (c, v) in conds.iter().zip(values.iter()) {
                eval_order(c, out, cond);
                eval_order(v, out, true);
            }
            eval_order(orelse, out, true);
        }
        Kind::Function(_) | Kind::ClosureExpr(_) => out.push((e.clone(), cond)),
        _ => out.push((e.clone(), cond)),
    }
}

pub fn stat_eval_order(s: &Node) -> Vec<(Node, bool)> {
    let mut out: Vec<(Node, bool)> = Vec::new();
    let k = s.k();
    match &*k {
        Kind::Assign { targets, exprs } => {
            let mut late: Vec<Node> = Vec::new();
            for tg in targets.iter() {
                if let Kind::Index { obj, key } = &*tg.k() {
                    for part in [obj, key] {
                        if matches!(&*part.k(), Kind::Name { .. }) || is_const(part) {
                            late.push(part.clone());
                        } else {
                            eval_order(part, &mut out, false);
                        }
                    }
                }
            }
            for e in exprs.iter() {
                eval_order(e, &mut out, false);
            }
            for part in late {
                eval_order(&part, &mut out, false);
            }
        }
        Kind::CallStat { call } => eval_order(call, &mut out, false),
        Kind::MultiAssign { expr, .. } => eval_order(expr, &mut out, false),
        Kind::SetListMulti { table, index, expr } => {
            eval_order(table, &mut out, false);
            eval_order(index, &mut out, false);
            eval_order(expr, &mut out, false);
        }
        Kind::Return { exprs } => {
            for e in exprs {
                eval_order(e, &mut out, false);
            }
        }
        _ => {}
    }
    out
}

fn term_exprs_of(term: &Option<Term>) -> Vec<Node> {
    match term {
        Some(Term::Cond(e, _, _)) => vec![e.clone()],
        Some(Term::Ret(exprs)) => exprs.clone(),
        Some(Term::ForIn(t)) => t.1.clone(),
        Some(Term::ForNum(t)) => t.1.clone(),
        _ => Vec::new(),
    }
}

fn term_eval_order_of(term: &Option<Term>) -> Vec<(Node, bool)> {
    let mut out: Vec<(Node, bool)> = Vec::new();
    for e in term_exprs_of(term) {
        eval_order(&e, &mut out, false);
    }
    out
}

fn same_var(a: &Var, b: &Var) -> bool {
    Rc::ptr_eq(a, b)
}

fn opt_same_var(a: &Option<Var>, b: &Option<Var>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

pub fn def_rhs(d: &DefRef) -> Option<Node> {
    if d.kind != DefKind::Def {
        return None;
    }
    let s = d.stat.as_ref()?;
    let dv = d.var.as_ref()?;
    if let Kind::Assign { targets, exprs } = &*s.k() {
        if targets.len() != exprs.len() {
            return None;
        }
        for (tg, e) in targets.iter().zip(exprs.iter()) {
            if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                if same_var(v, dv) {
                    return Some(e.clone());
                }
            }
        }
    }
    None
}

pub fn uses_per_def(an: &Analysis) -> UpdCache {
    let mut cnt: UpdCache = HashMap::new();
    let mut closes: HashSet<u64> = HashSet::new();
    {
        let af = an.f.borrow();
        for b in af.cfg.blocks() {
            let stats = b.borrow().stats.clone();
            for st in &stats {
                if let Kind::Close { var } = &*st.k() {
                    closes.insert(var.id);
                }
            }
        }
    }
    for (_nid, (node, ds)) in an.reach.iter() {
        if closes.contains(&node.id) {
            continue;
        }
        for d in ds {
            if d.id >= 0 {
                cnt.entry(d.id)
                    .or_default()
                    .push((Some(node.clone()), ds.clone()));
            }
        }
    }
    for (_v, key, ds) in &an.capreach {
        let ds2: Vec<DefRef> = match key {
            CapKey::Chain(c) => {
                let mut l = ds.clone();
                l.push(c.d.clone());
                l
            }
            _ => ds.clone(),
        };
        for d in &ds2 {
            if d.id >= 0 {
                cnt.entry(d.id).or_default().push((None, ds2.clone()));
            }
        }
    }
    cnt
}

fn blocks_of(f: &FuncRef) -> Vec<Block> {
    let fd = f.borrow();
    match &fd.cfg {
        Some(c) => c.blocks(),
        None => Vec::new(),
    }
}

pub fn const_prop(f: &FuncRef, an: &Analysis) -> bool {
    let mut repl: HashMap<u64, Node> = HashMap::new();
    for (_nid, (node, ds)) in an.reach.iter() {
        if ds.is_empty() {
            continue;
        }
        let mut val: Option<Node> = None;
        let mut ok = true;
        for d in ds {
            let e = match def_rhs(d) {
                Some(e) => e,
                None => {
                    ok = false;
                    break;
                }
            };
            if !is_const(&e) {
                ok = false;
                break;
            }
            match &val {
                None => val = Some(e),
                Some(v) => {
                    if const_key(v) != const_key(&e) {
                        ok = false;
                        break;
                    }
                }
            }
        }
        if ok {
            if let Some(v) = val {
                if let Kind::Str(s) = &*v.k() {
                    if s.chars().count() > 300 {
                        continue;
                    }
                }
                repl.insert(node.id, v);
            }
        }
    }
    if repl.is_empty() {
        return false;
    }
    let hit = Rc::new(Cell::new(false));
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        {
            let hit2 = hit.clone();
            let mut rw = |e: &Node| -> Option<Node> {
                match repl.get(&e.id) {
                    Some(r) => {
                        hit2.set(true);
                        Some(copy_const(r))
                    }
                    None => None,
                }
            };
            rewrite_block(&stats, &mut rw);
        }
        let term = b.borrow().term.clone();
        if let Some(t) = term {
            let hit2 = hit.clone();
            let mut rw = |e: &Node| -> Option<Node> {
                match repl.get(&e.id) {
                    Some(r) => {
                        hit2.set(true);
                        Some(copy_const(r))
                    }
                    None => None,
                }
            };
            b.borrow_mut().term = Some(rewrite_term(&t, &mut rw));
        }
    }
    hit.get()
}

// Made by LeakD

pub fn copy_const(e: &Node) -> Node {
    match &*e.k() {
        Kind::Number(n) => ast::Number(n.to_num()),
        Kind::Str(s) => ast::String(s),
        Kind::Nil => ast::Nil(),
        Kind::TrueE => ast::TrueE(),
        Kind::FalseE => ast::FalseE(),
        _ => e.clone(),
    }
}

pub const PURE_BUILTINS: &[&str] = &[
    "type",
    "typeof",
    "rawequal",
    "rawlen",
    "rawget",
    "select",
    "tonumber",
    "math.floor",
    "math.ceil",
    "math.abs",
    "math.max",
    "math.min",
    "math.sqrt",
    "math.fmod",
    "string.len",
    "string.byte",
    "string.char",
    "string.sub",
    "string.rep",
    "string.lower",
    "string.upper",
    "string.reverse",
    "bit32.band",
    "bit32.bor",
    "bit32.bxor",
    "bit32.bnot",
    "bit32.lshift",
    "bit32.rshift",
    "bit32.arshift",
    "bit32.btest",
    "bit32.extract",
    "bit32.replace",
    "bit32.lrotate",
    "bit32.rrotate",
];

pub fn builtin_name(e: &Node) -> Option<String> {
    match &*e.k() {
        Kind::Name { var: None, name } => Some(name.to_string()),
        Kind::Index { obj, key } => match (&*obj.k(), &*key.k()) {
            (Kind::Name { var: None, name }, Kind::Str(k)) => Some(format!("{}.{}", name, k)),
            _ => None,
        },
        _ => None,
    }
}

pub fn is_pure(e: &Node) -> bool {
    match &*e.k() {
        Kind::Call { func, args } => match builtin_name(func) {
            Some(name) => PURE_BUILTINS.contains(&name.as_str()) && args.iter().all(is_pure),
            None => false,
        },
        Kind::Number(_)
        | Kind::Str(_)
        | Kind::Nil
        | Kind::TrueE
        | Kind::FalseE
        | Kind::Vararg
        | Kind::Function(_)
        | Kind::ClosureExpr(_) => true,
        Kind::Name { .. } => true,
        Kind::Paren { expr } => is_pure(expr),
        Kind::UnOp { op, operand } => *op == "not" && is_pure(operand),
        Kind::BinOp { op, left, right } => {
            if *op == "and" || *op == "or" || *op == "==" || *op == "~=" {
                return is_pure(left) && is_pure(right);
            }
            is_const(left) && is_const(right)
        }
        Kind::Table(fields) => fields.iter().all(|ast::Field(kind, key, value)| {
            (*kind != FieldKind::Expr || key.as_ref().map(is_pure).unwrap_or(false))
                && is_pure(value)
        }),
        _ => false,
    }
}

pub fn drop_pure_callstats(f: &FuncRef) -> bool {
    let mut changed = false;
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        let n = stats.len();
        let kept: Vec<Node> = stats
            .into_iter()
            .filter(|s| {
                !matches!(&*s.k(), Kind::CallStat { call }
                    if matches!(&*call.k(), Kind::Call { .. }) && is_pure(call))
            })
            .collect();
        changed |= kept.len() != n;
        b.borrow_mut().stats = kept;
    }
    changed
}

fn node_name_var(n: &Node) -> Option<(String, Option<Var>)> {
    match &*n.k() {
        Kind::Name { name, var } => Some((name.to_string(), var.clone())),
        _ => None,
    }
}

pub fn reverse_copy_prop(f: &FuncRef, an: &Analysis) -> bool {
    let captured = captured_webs(&f.borrow());
    let usecnt = uses_per_def(an);
    let mut defsite: HashMap<(u64, u64), DefRef> = HashMap::new();
    for d in &an.defs {
        if d.kind == DefKind::Def {
            if let (Some(s), Some(v)) = (&d.stat, &d.var) {
                defsite.insert((s.id, var_id(v)), d.clone());
            }
        }
    }
    let mut changed = false;
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        for i in 0..stats.len() {
            let st = stats[i].clone();
            let (tg, e) = match &*st.k() {
                Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                    (targets[0].clone(), exprs[0].clone())
                }
                _ => continue,
            };
            let x = match &*tg.k() {
                Kind::Name { var: Some(v), .. } => v.clone(),
                _ => continue,
            };
            let y = match &*e.k() {
                Kind::Name { var: Some(v), .. } => v.clone(),
                _ => continue,
            };
            if same_var(&x, &y) || captured.contains(&var_id(&x)) || captured.contains(&var_id(&y))
            {
                continue;
            }
            if !is_temp(&y) {
                continue;
            }
            let d = match defsite.get(&(st.id, var_id(&x))) {
                Some(d) => d.clone(),
                None => continue,
            };
            if !usecnt.get(&d.id).map(|u| !u.is_empty()).unwrap_or(false) {
                continue;
            }
            let mut reps: Vec<Node> = Vec::new();
            let mut stop = false;
            for st2 in &stats[i + 1..] {
                for e2 in stat_exprs(st2) {
                    for n in ast::walk(&e2) {
                        if let Kind::Name { var: Some(v), .. } = &*n.k() {
                            if same_var(v, &y) {
                                let whole_rhs = matches!(&*st2.k(), Kind::Assign { exprs, .. }
                                    if exprs.len() == 1 && Rc::ptr_eq(&exprs[0], &n));
                                if !whole_rhs {
                                    reps.push(n.clone());
                                }
                            }
                        }
                    }
                }
                if stat_defs(st2).iter().any(|v| same_var(v, &x))
                    || stat_defs(st2).iter().any(|v| same_var(v, &y))
                {
                    stop = true;
                    break;
                }
            }
            if !stop {
                for e2 in term_exprs(&b) {
                    for n in ast::walk(&e2) {
                        if let Kind::Name { var: Some(v), .. } = &*n.k() {
                            if same_var(v, &y) {
                                reps.push(n.clone());
                            }
                        }
                    }
                }
            }
            for n in reps {
                if let Kind::Name { var, name } = &mut *n.km() {
                    *var = Some(x.clone());
                    *name = var_name(&x).into();
                }
                changed = true;
            }
        }
    }
    changed
}

pub fn dead_code(f: &FuncRef, an: &Analysis) -> bool {
    let usecnt = uses_per_def(an);
    let mut dead: HashSet<(u64, u64)> = HashSet::new();
    for d in &an.defs {
        if d.kind != DefKind::Def {
            continue;
        }
        if usecnt.get(&d.id).map(|u| !u.is_empty()).unwrap_or(false) {
            continue;
        }
        if let (Some(s), Some(v)) = (&d.stat, &d.var) {
            dead.insert((s.id, var_id(v)));
        }
    }
    if dead.is_empty() {
        return false;
    }
    let mut changed = false;
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        let mut out: Vec<Node> = Vec::new();
        for s in stats {
            let target_dead = |tg: &Node, sid: u64| -> bool {
                match &*tg.k() {
                    Kind::Name { var: Some(v), .. } => dead.contains(&(sid, var_id(v))),
                    _ => false,
                }
            };
            let is_assign = {
                let k = s.k();
                match &*k {
                    Kind::Assign { targets, .. } => targets.iter().any(|tg| target_dead(tg, s.id)),
                    _ => false,
                }
            };
            if is_assign {
                let (nt, ne) = {
                    let k = s.k();
                    match &*k {
                        Kind::Assign { targets, exprs } => ((**targets).clone(), (**exprs).clone()),
                        _ => unreachable!(),
                    }
                };
                if nt.len() == ne.len() {
                    let mut keep_t: Vec<Option<Node>> = Vec::new();
                    let mut keep_e: Vec<Node> = Vec::new();
                    for (tg, e) in nt.iter().zip(ne.iter()) {
                        if target_dead(tg, s.id) {
                            if is_pure(e) {
                                changed = true;
                                continue;
                            }
                            if matches!(&*e.k(), Kind::Call { .. } | Kind::Method { .. }) {
                                changed = true;
                                keep_t.push(None);
                                keep_e.push(ast::CallStat(e.clone()));
                                continue;
                            }
                        }
                        keep_t.push(Some(tg.clone()));
                        keep_e.push(e.clone());
                    }
                    let mut real: Vec<(Node, Node)> = Vec::new();
                    let mut calls: Vec<Node> = Vec::new();
                    for (kt, ke) in keep_t.iter().zip(keep_e.iter()) {
                        match kt {
                            Some(tg) => real.push((tg.clone(), ke.clone())),
                            None => calls.push(ke.clone()),
                        }
                    }
                    if !real.is_empty() {
                        if !calls.is_empty() {
                            for (kt, ke) in keep_t.iter().zip(keep_e.iter()) {
                                match kt {
                                    None => out.push(ke.clone()),
                                    Some(tg) => {
                                        out.push(ast::Assign(vec![tg.clone()], vec![ke.clone()]))
                                    }
                                }
                            }
                        } else {
                            if let Kind::Assign { targets, exprs } = &mut *s.km() {
                                *targets = Rc::new(real.iter().map(|(tg, _)| tg.clone()).collect());
                                *exprs = Rc::new(real.iter().map(|(_, e)| e.clone()).collect());
                            }
                            out.push(s.clone());
                        }
                    } else {
                        out.extend(calls);
                    }
                    continue;
                } else if ne.len() == 1
                    && matches!(&*ne[0].k(), Kind::Call { .. } | Kind::Method { .. })
                {
                    let all_dead = nt.iter().all(|tg| target_dead(tg, s.id));
                    if all_dead {
                        out.push(ast::CallStat(ne[0].clone()));
                        changed = true;
                        continue;
                    }
                    let mut targets = nt.clone();
                    while targets.len() > 1 && target_dead(targets.last().unwrap(), s.id) {
                        targets.pop();
                        changed = true;
                    }
                    if let Kind::Assign { targets: cur, .. } = &mut *s.km() {
                        *cur = Rc::new(targets);
                    }
                }
            }
            out.push(s.clone());
        }
        b.borrow_mut().stats = out;
    }
    changed
}

pub type SingleMap = HashMap<u64, (Node, Var)>;

pub fn replace_node(
    target: &Node,
    new: &Node,
) -> (Box<dyn FnMut(&Node) -> Option<Node>>, Rc<Cell<bool>>) {
    let found = Rc::new(Cell::new(false));
    let t = target.clone();
    let nw = new.clone();
    let f2 = found.clone();
    let f: Box<dyn FnMut(&Node) -> Option<Node>> = Box::new(move |e: &Node| {
        if Rc::ptr_eq(e, &t) {
            f2.set(true);
            Some(nw.clone())
        } else {
            None
        }
    });
    (f, found)
}

pub fn is_target_prefix(holder: &Node, node: &Node) -> bool {
    if let Kind::Assign { targets, .. } = &*holder.k() {
        for tg in targets.iter() {
            if let Kind::Index { obj, key } = &*tg.k() {
                if Rc::ptr_eq(obj, node) || Rc::ptr_eq(key, node) {
                    return true;
                }
            }
        }
    }
    false
}

fn needs_paren_position_in(holder: Option<&Node>, term: &Option<Term>, node: &Node) -> bool {
    let mut lists: Vec<Vec<Node>> = Vec::new();
    let roots: Vec<Node>;
    match holder {
        None => {
            if let Some(Term::Ret(exprs)) = term {
                lists.push(exprs.clone());
            }
            roots = term_exprs_of(term);
        }
        Some(h) => {
            {
                let k = h.k();
                if let Kind::Assign { targets, exprs } = &*k {
                    if targets.len() > exprs.len() {
                        lists.push((**exprs).clone());
                    }
                }
            }
            roots = stat_exprs(h);
        }
    }
    for r in &roots {
        for n in ast::walk(r) {
            match &*n.k() {
                Kind::Call { args, .. } => lists.push(args.as_ref().clone()),
                Kind::Method(d) => lists.push(d.args.clone()),
                Kind::Table(fields) => {
                    let pos: Vec<Node> = fields
                        .iter()
                        .filter(|ast::Field(kind, _, _)| *kind == FieldKind::Pos)
                        .map(|ast::Field(_, _, v)| v.clone())
                        .collect();
                    if !pos.is_empty() {
                        lists.push(pos);
                    }
                }
                _ => {}
            }
        }
    }
    for l in &lists {
        if let Some(last) = l.last() {
            if Rc::ptr_eq(last, node) {
                return true;
            }
        }
    }
    false
}

// by prostone

fn truncate_if_needed_in(
    holder: Option<&Node>,
    term: &Option<Term>,
    node: &Node,
    e: &Node,
) -> Node {
    if needs_paren_position_in(holder, term, node) {
        ast::Paren(e.clone())
    } else {
        e.clone()
    }
}

pub fn fold_block(
    _f: &FuncRef,
    b: &Block,
    single: &SingleMap,
    local: &HashSet<u64>,
    captured: &HashSet<u64>,
) -> bool {
    let (mut stats, mut term) = {
        let bd = b.borrow();
        (bd.stats.clone(), bd.term.clone())
    };
    let mut changed = false;
    let mut j: i64 = stats.len() as i64;
    while j >= 0 {
        let holder: Option<Node> = if j as usize == stats.len() {
            None
        } else {
            Some(stats[j as usize].clone())
        };
        let mut items: Vec<(Node, bool)> = match &holder {
            None => term_eval_order_of(&term),
            Some(h) => stat_eval_order(h),
        };
        let mut k: i64 = j - 1;
        let mut skip_defs: HashSet<u64> = HashSet::new();
        let mut skip_reads = false;
        let mut skip_meta = false;
        while k >= 0 {
            let t = stats[k as usize].clone();
            {
                let tk = t.k();
                if matches!(&*tk, Kind::Close { .. }) {
                    drop(tk);
                    k -= 1;
                    continue;
                }
            }
            let mut cand: Option<(usize, Node, bool)> = None;
            {
                let tk = t.k();
                match &*tk {
                    Kind::Assign { targets, exprs } => {
                        if targets.len() == 1 && exprs.len() == 1 {
                            if let Kind::Name { var: Some(v), .. } = &*targets[0].k() {
                                for (pos, (node, cond)) in items.iter().enumerate() {
                                    let matches_node = match &*node.k() {
                                        Kind::Name { var: Some(nv), .. } => Rc::ptr_eq(nv, v),
                                        _ => false,
                                    };
                                    if matches_node {
                                        if let Some((dstat, _)) = single.get(&node.id) {
                                            if Rc::ptr_eq(dstat, &t) {
                                                cand = Some((pos, node.clone(), *cond));
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Kind::MultiAssign { var: v, .. } => {
                        for (pos, (node, cond)) in items.iter().enumerate() {
                            let matches_node = match &*node.k() {
                                Kind::MultiRef { var: nv } => Rc::ptr_eq(nv, v),
                                _ => false,
                            };
                            if matches_node {
                                if let Some((dstat, _)) = single.get(&node.id) {
                                    if Rc::ptr_eq(dstat, &t) {
                                        cand = Some((pos, node.clone(), *cond));
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            if cand.is_none() {
                let mut crossed = false;
                {
                    let tk = t.k();
                    if let Kind::Assign { targets, exprs } = &*tk {
                        if targets.len() == exprs.len() {
                            let all_local = targets.iter().all(|tg| match &*tg.k() {
                                Kind::Name { var: Some(v), .. } => {
                                    let id = var_id(v);
                                    local.contains(&id) && !captured.contains(&id)
                                }
                                _ => false,
                            });
                            if all_local {
                                let te: Vec<Eff> =
                                    exprs.iter().map(|e| effects(e, local, captured)).collect();
                                if !te.iter().any(|x| x.calls) {
                                    for tg in targets.iter() {
                                        if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                                            skip_defs.insert(var_id(v));
                                        }
                                    }
                                    skip_reads = skip_reads || te.iter().any(|x| x.reads);
                                    skip_meta = skip_meta || te.iter().any(|x| x.meta);
                                    crossed = true;
                                }
                            }
                        }
                    }
                }
                if crossed {
                    k -= 1;
                    continue;
                }
                break;
            }
            let (pos, node, cond) = cand.unwrap();
            let e_rhs = {
                let tk = t.k();
                match &*tk {
                    Kind::Assign { exprs, .. } => exprs[0].clone(),
                    Kind::MultiAssign { expr, .. } => expr.clone(),
                    _ => unreachable!(),
                }
            };
            let eff = effects(&e_rhs, local, captured);
            if cond && (eff.calls || eff.reads || eff.meta) {
                break;
            }
            if !eff.locals.is_disjoint(&skip_defs)
                || ((eff.calls || eff.meta) && (skip_reads || skip_meta))
                || (eff.reads && skip_meta)
            {
                break;
            }
            let mut before: Vec<(Node, bool)> = items[..pos].to_vec();
            if let Some(h) = &holder {
                if matches!(&*h.k(), Kind::Assign { .. }) && is_target_prefix(h, &node) {
                    before.clear();
                }
            }
            if eff.calls || eff.reads || eff.meta {
                let mut ok = true;
                for (bn, _) in before.iter() {
                    let bk = bn.k();
                    if matches!(
                        &*bk,
                        Kind::Call { .. } | Kind::Method { .. } | Kind::MultiRef { .. }
                    ) {
                        ok = false;
                        break;
                    }
                    if eff.calls {
                        match &*bk {
                            Kind::Index { .. } => {
                                ok = false;
                                break;
                            }
                            Kind::Name { var, .. } => {
                                let escapes = match var {
                                    None => true,
                                    Some(v) => {
                                        let id = var_id(v);
                                        captured.contains(&id) || !local.contains(&id)
                                    }
                                };
                                if escapes {
                                    ok = false;
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                    if is_meta_op(bn) || (eff.meta && matches!(&*bk, Kind::Index { .. })) {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    break;
                }
            }
            let mut new = e_rhs.clone();
            let def_is_assign = matches!(&*t.k(), Kind::Assign { .. });
            if def_is_assign
                && matches!(&*new.k(), Kind::Call { .. } | Kind::Method { .. })
                && matches!(&*node.k(), Kind::Name { .. })
            {
                new = truncate_if_needed_in(holder.as_ref(), &term, &node, &new);
            }
            let (mut rfn, found) = replace_node(&node, &new);
            if holder.is_none() {
                if term.is_some() {
                    term = term.as_ref().map(|tr| rewrite_term(tr, &mut *rfn));
                }
            } else {
                let h = holder.as_ref().unwrap();
                rewrite_stat_ir(h, &mut *rfn);
                let is_assign_holder = matches!(&*h.k(), Kind::Assign { .. });
                if is_assign_holder {
                    if let Kind::Assign { targets, .. } = &mut *h.km() {
                        let mut newt: Vec<Node> = Vec::with_capacity(targets.len());
                        for tg in targets.iter() {
                            if matches!(&*tg.k(), Kind::Name { .. }) {
                                newt.push(tg.clone());
                            } else {
                                newt.push(ast::rewrite_expr(tg, &mut *rfn));
                            }
                        }
                        *targets = Rc::new(newt);
                    }
                }
            }
            if !found.get() {
                break;
            }
            stats.remove(k as usize);
            j -= 1;
            changed = true;
            items = match &holder {
                None => term_eval_order_of(&term),
                Some(h) => stat_eval_order(h),
            };
            k -= 1;
        }
        j -= 1;
    }
    {
        let mut bd = b.borrow_mut();
        bd.stats = stats;
        bd.term = term;
    }
    changed
}

pub fn fold_exprs(f: &FuncRef, an: &Analysis) -> bool {
    let local = an.local.clone();
    let captured = captured_webs(&f.borrow());
    let usecnt = uses_per_def(an);
    let mut single: SingleMap = HashMap::new();
    for d in &an.defs {
        if d.kind != DefKind::Def {
            continue;
        }
        let us = match usecnt.get(&d.id) {
            Some(u) => u,
            None => continue,
        };
        if us.len() != 1 {
            continue;
        }
        let (node_opt, ds) = &us[0];
        if node_opt.is_none() || ds.len() != 1 {
            continue;
        }
        let node = node_opt.as_ref().unwrap();
        let s = match &d.stat {
            Some(s) => s.clone(),
            None => continue,
        };
        let is_assign = {
            let k = s.k();
            match &*k {
                Kind::Assign { targets, exprs } => targets.len() == 1 && exprs.len() == 1,
                Kind::MultiAssign { .. } => true,
                _ => false,
            }
        };
        if is_assign {
            let var = match &d.var {
                Some(v) => v.clone(),
                None => continue,
            };
            single.insert(node.id, (s, var));
        }
    }
    let mut changed = false;
    for b in blocks_of(f) {
        if fold_block(f, &b, &single, &local, &captured) {
            changed = true;
        }
    }
    if fold_loop_headers(f, &single, &local, &captured) {
        changed = true;
    }
    changed
}

pub fn loop_entry_pred(h: &Block) -> Option<Block> {
    let t = h.borrow().term.clone();
    let body = match t {
        Some(Term::ForIn(t)) => t.2,
        Some(Term::ForNum(t)) => t.2,
        _ => return None,
    };
    let mut seen: HashSet<u64> = HashSet::new();
    seen.insert(h.borrow().id);
    let mut stack = vec![body];
    while let Some(x) = stack.pop() {
        let xid = x.borrow().id;
        if seen.contains(&xid) {
            continue;
        }
        seen.insert(xid);
        let succs = x.borrow().succs();
        stack.extend(succs);
    }
    let preds = h.borrow().preds.clone();
    let entries: Vec<Block> = preds
        .into_iter()
        .filter(|p| !seen.contains(&p.borrow().id))
        .collect();
    if entries.len() == 1 {
        let p = entries[0].clone();
        let jumps_here = match p.borrow().term.clone() {
            Some(Term::Jump(t)) => Rc::ptr_eq(&t, h),
            _ => false,
        };
        if jumps_here {
            return Some(p);
        }
    }
    None
}

fn count_var_uses(blocks: &[Block], var: &Var) -> usize {
    let mut cnt = 0usize;
    for b2 in blocks {
        let stats = b2.borrow().stats.clone();
        for st in &stats {
            for e in stat_exprs(st) {
                let mut ns: Vec<Node> = Vec::new();
                expr_vars(&e, &mut ns);
                for n in ns {
                    if let Kind::Name { var: Some(v), .. } = &*n.k() {
                        if Rc::ptr_eq(&v, var) {
                            cnt += 1;
                        }
                    }
                }
            }
        }
        for e in term_exprs(b2) {
            let mut ns: Vec<Node> = Vec::new();
            expr_vars(&e, &mut ns);
            for n in ns {
                if let Kind::Name { var: Some(v), .. } = &*n.k() {
                    if Rc::ptr_eq(&v, var) {
                        cnt += 1;
                    }
                }
            }
        }
    }
    cnt
}

pub fn fold_loop_headers(
    f: &FuncRef,
    single: &SingleMap,
    local: &HashSet<u64>,
    captured: &HashSet<u64>,
) -> bool {
    let mut changed = false;
    let blocks = {
        let mut fd = f.borrow_mut();
        match &mut fd.cfg {
            Some(c) => c.compute_preds(),
            None => return false,
        }
    };
    for h in &blocks {
        let t = h.borrow().term.clone();
        let is_forin = matches!(t, Some(Term::ForIn(..)));
        if !is_forin && !matches!(t, Some(Term::ForNum(..))) {
            continue;
        }
        let p = match loop_entry_pred(h) {
            Some(p) => p,
            None => continue,
        };
        if is_forin && !p.borrow().stats.is_empty() {
            let (names, iters, body, exit) = match t.clone().unwrap() {
                Term::ForIn(t) => *t,
                _ => unreachable!(),
            };
            let last = p.borrow().stats.last().unwrap().clone();
            let ok_shape = {
                let k = last.k();
                match &*k {
                    Kind::Assign { targets, exprs } => {
                        exprs.len() == 1
                            && matches!(&*exprs[0].k(), Kind::Call { .. } | Kind::Method { .. })
                            && targets.len() == iters.len()
                            && iters.iter().all(|x| matches!(&*x.k(), Kind::Name { .. }))
                            && targets.iter().zip(iters.iter()).all(|(tg, it)| {
                                match (&*tg.k(), &*it.k()) {
                                    (
                                        Kind::Name { var: Some(a), .. },
                                        Kind::Name { var: Some(b), .. },
                                    ) => Rc::ptr_eq(a, b),
                                    _ => false,
                                }
                            })
                    }
                    _ => false,
                }
            };
            if ok_shape {
                let mut ok = true;
                for it in &iters {
                    let itv = match &*it.k() {
                        Kind::Name { var: Some(v), .. } => v.clone(),
                        _ => {
                            ok = false;
                            break;
                        }
                    };
                    if count_var_uses(&blocks, &itv) != 1 {
                        ok = false;
                    }
                }
                if ok {
                    let call = match &*last.k() {
                        Kind::Assign { exprs, .. } => exprs[0].clone(),
                        _ => unreachable!(),
                    };
                    h.borrow_mut().term =
                        Some(Term::ForIn(Box::new((names, vec![call], body, exit))));
                    p.borrow_mut().stats.pop();
                    changed = true;
                    continue;
                }
            }
        }
        let fake = BlockData::new(p.borrow().stats.clone());
        fake.borrow_mut().term = h.borrow().term.clone();
        if fold_block(f, &fake, single, local, captured) {
            h.borrow_mut().term = fake.borrow().term.clone();
            p.borrow_mut().stats = fake.borrow().stats.clone();
            changed = true;
        }
    }
    changed
}

// Powered by LeakD

fn num_eq(a: &Num, b: &Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x == y,
        (Num::Float(x), Num::Float(y)) => x == y,
        (Num::Int(x), Num::Float(y)) | (Num::Float(y), Num::Int(x)) => {
            let y = *y;
            if y.is_nan() || y.is_infinite() || y.fract() != 0.0 {
                return false;
            }
            if y >= 1.701_411_834_604_692_3e38 || y < -1.701_411_834_604_692_3e38 {
                return (*x).to_i128() as f64 == y;
            }
            *x == y as i128
        }
    }
}

fn num_repr(n: &Num) -> String {
    match n {
        Num::Int(i) => i.to_string(),
        Num::Float(f) => py_repr_float(*f),
    }
}

pub fn same_expr(a: &Node, b: &Node) -> bool {
    match (&*a.k(), &*b.k()) {
        (Kind::Name { var: va, name: na }, Kind::Name { var: vb, name: nb }) => {
            opt_same_var(va, vb) && na == nb
        }
        (Kind::Number(x), Kind::Number(y)) => num_eq(&x.to_num(), &y.to_num()),
        (Kind::Str(x), Kind::Str(y)) => x == y,
        (Kind::Index { obj: o1, key: k1 }, Kind::Index { obj: o2, key: k2 }) => {
            same_expr(o1, o2) && same_expr(k1, k2)
        }
        (Kind::Nil, Kind::Nil) | (Kind::TrueE, Kind::TrueE) | (Kind::FalseE, Kind::FalseE) => true,
        _ => false,
    }
}

pub fn method_sugar(f: &FuncRef) -> bool {
    let changed = Rc::new(Cell::new(false));
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        {
            let changed2 = changed.clone();
            let mut fnr = |e: &Node| -> Option<Node> {
                let k = e.k();
                if let Kind::Call { func, args } = &*k {
                    if let Kind::Index { obj, key } = &*func.k() {
                        if let Kind::Str(s) = &*key.k() {
                            if ast::is_ident(s)
                                && !args.is_empty()
                                && same_expr(&args[0], obj)
                                && matches!(&*obj.k(), Kind::Name { .. })
                            {
                                changed2.set(true);
                                return Some(ast::Method(obj.clone(), s, args[1..].to_vec()));
                            }
                        }
                    }
                }
                None
            };
            rewrite_block(&stats, &mut fnr);
            let term = b.borrow().term.clone();
            if let Some(t) = term {
                b.borrow_mut().term = Some(rewrite_term(&t, &mut fnr));
            }
        }
    }
    changed.get()
}

pub fn copy_prop(f: &FuncRef, an: &Analysis) -> bool {
    let captured = captured_webs(&f.borrow());
    let local = &an.local;
    let mut repl: HashMap<u64, Node> = HashMap::new();
    for (nid, (node, ds)) in an.reach.iter() {
        if ds.len() != 1 {
            continue;
        }
        let node_var = match &*node.k() {
            Kind::Name { var, .. } => var.clone(),
            Kind::MultiRef { var } => Some(var.clone()),
            Kind::SelectN { var, .. } => Some(var.clone()),
            _ => None,
        };
        let node_var = match node_var {
            Some(v) => v,
            None => continue,
        };
        if captured.contains(&var_id(&node_var)) {
            continue;
        }
        let d = &ds[0];
        let e = match def_rhs(d) {
            Some(e) => e,
            None => continue,
        };
        let y = match &*e.k() {
            Kind::Name { var: Some(v), .. } => v.clone(),
            _ => continue,
        };
        let yid = var_id(&y);
        if !local.contains(&yid) || captured.contains(&yid) {
            continue;
        }
        if is_temp(&y) && !is_temp(&node_var) {
            continue;
        }
        let v_copy = match an.version_at(e.id) {
            Some(v) => v.clone(),
            None => continue,
        };
        let w = match an.watch.get(&node.id) {
            Some(w) => w,
            None => continue,
        };
        let wv = match w.get(&yid) {
            Some(x) => x,
            None => continue,
        };
        if crate::ir::ssa::same_version(wv, &Some(v_copy)) {
            repl.insert(*nid, e);
        }
    }
    if repl.is_empty() {
        return false;
    }
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        {
            let mut rw = |n: &Node| -> Option<Node> {
                match repl.get(&n.id).and_then(node_name_var) {
                    Some((name, var)) => Some(ast::Name(&name, var)),
                    None => None,
                }
            };
            rewrite_block(&stats, &mut rw);
        }
        let term = b.borrow().term.clone();
        if let Some(t) = term {
            let mut rw = |n: &Node| -> Option<Node> {
                match repl.get(&n.id).and_then(node_name_var) {
                    Some((name, var)) => Some(ast::Name(&name, var)),
                    None => None,
                }
            };
            b.borrow_mut().term = Some(rewrite_term(&t, &mut rw));
        }
    }
    true
}

pub const STDLIBS: &[&str] = &[
    "string",
    "table",
    "math",
    "bit32",
    "utf8",
    "coroutine",
    "os",
    "buffer",
    "debug",
    "task",
];

pub fn extern_copy_prop(f: &FuncRef, an: &Analysis) -> bool {
    let local = &an.local;
    let captured = captured_webs(&f.borrow());
    let usecnt = uses_per_def(an);
    let mut defsite: HashMap<(u64, u64), DefRef> = HashMap::new();
    for d in &an.defs {
        if d.kind == DefKind::Def {
            if let (Some(s), Some(v)) = (&d.stat, &d.var) {
                defsite.insert((s.id, var_id(v)), d.clone());
            }
        }
    }
    let mut changed = false;
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        for i in 0..stats.len() {
            let st = stats[i].clone();
            let (tg, e) = match &*st.k() {
                Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                    (targets[0].clone(), exprs[0].clone())
                }
                _ => continue,
            };
            let ek = e.k();
            let (e_var, e_name) = match &*ek {
                Kind::Name { var, name } => (var.clone(), name.to_string()),
                _ => continue,
            };
            drop(ek);
            if e_var.is_none() && !STDLIBS.contains(&e_name.as_str()) {
                continue;
            }
            let x = match &*tg.k() {
                Kind::Name { var: Some(v), .. } => v.clone(),
                _ => continue,
            };
            let xid = var_id(&x);
            if !local.contains(&xid) || captured.contains(&xid) {
                continue;
            }
            if let Some(y) = &e_var {
                if local.contains(&var_id(y)) {
                    continue;
                }
            }
            let d = match defsite.get(&(st.id, xid)) {
                Some(d) => d.clone(),
                None => continue,
            };
            let us = match usecnt.get(&d.id) {
                Some(us) => us,
                None => continue,
            };
            if us.is_empty() || us.iter().any(|(node, ds)| node.is_none() || ds.len() != 1) {
                continue;
            }
            let want: HashSet<u64> = us
                .iter()
                .filter_map(|(node, _)| node.as_ref().map(|n| n.id))
                .collect();
            let mut found: Vec<Node> = Vec::new();
            let mut barrier = false;
            let mut st2_list: Vec<Option<Node>> =
                stats[i + 1..].iter().map(|s| Some(s.clone())).collect();
            st2_list.push(None);
            for st2 in &st2_list {
                let items = match st2 {
                    Some(s) => stat_eval_order(s),
                    None => term_eval_order_of(&b.borrow().term),
                };
                for (node, _cond) in items {
                    let is_wanted = match &*node.k() {
                        Kind::Name { var: Some(v), .. } => {
                            want.contains(&node.id) && Rc::ptr_eq(v, &x)
                        }
                        _ => false,
                    };
                    if is_wanted {
                        found.push(node);
                    } else if matches!(
                        &*node.k(),
                        Kind::Call { .. } | Kind::Method { .. } | Kind::MultiRef { .. }
                    ) {
                        barrier = true;
                        break;
                    }
                }
                if barrier || st2.is_none() || found.len() == want.len() {
                    break;
                }
                if let Some(s) = st2 {
                    {
                        let k = s.k();
                        if let Kind::Assign { targets, .. } = &*k {
                            if targets.iter().any(|t2| match (&*t2.k(), &e_var) {
                                (Kind::Name { var: Some(v), name }, Some(y)) => {
                                    Rc::ptr_eq(v, y) && &**name == e_name.as_str()
                                }
                                _ => false,
                            }) {
                                break;
                            }
                        }
                        if stat_defs(s).iter().any(|d| Rc::ptr_eq(d, &x))
                            || matches!(&*k, Kind::SetListMulti { .. })
                        {
                            break;
                        }
                    }
                }
            }
            if found.len() != want.len() {
                continue;
            }
            for node in found {
                if let Kind::Name { name, var } = &mut *node.km() {
                    *name = e_name.clone().into();
                    *var = e_var.clone();
                }
            }
            changed = true;
        }
    }
    changed
}

thread_local! {
    static FOLD_LIBS: RefCell<HashSet<String>> =
        RefCell::new(["bit32"].iter().map(|s| s.to_string()).collect());
}

pub fn set_fold_libs(names: HashSet<String>) {
    FOLD_LIBS.with(|c| *c.borrow_mut() = names);
}

pub fn is_fold_lib(name: &str) -> bool {
    FOLD_LIBS.with(|c| c.borrow().contains(name))
}

fn const_value_node(v: &Value) -> Option<Node> {
    match v {
        Value::Nil => Some(ast::Nil()),
        Value::Bool(true) => Some(ast::TrueE()),
        Value::Bool(false) => Some(ast::FalseE()),
        Value::Num(Num::Int(i)) => Some(ast::Number(Num::Int(*i))),
        Value::Num(Num::Float(f)) => {
            if f.is_nan() || f.is_infinite() {
                None
            } else {
                Some(ast::Number(Num::Float(*f)))
            }
        }
        Value::Str(s) => Some(ast::String(s)),
        _ => None,
    }
}

pub fn fold_constants(f: &FuncRef) -> bool {
    let changed = Rc::new(Cell::new(false));
    for b in blocks_of(f) {
        let stats = b.borrow().stats.clone();
        {
            let changed2 = changed.clone();
            let mut fnr = |e: &Node| -> Option<Node> {
                let k = e.k();
                match &*k {
                    Kind::BinOp { .. } | Kind::UnOp { .. } => {
                        let kids = k.children();
                        if kids.iter().all(is_const) {
                            let mut lk =
                                |_n: &Node| -> Result<Value, MvError> { Err(MvError::NotConst) };
                            if let Ok(v) = const_eval(e, &mut lk) {
                                if let Some(node) = const_value_node(&v) {
                                    changed2.set(true);
                                    return Some(node);
                                }
                            }
                        }
                    }
                    Kind::Paren { expr } => {
                        if matches!(
                            &*expr.k(),
                            Kind::Number(_)
                                | Kind::Str(_)
                                | Kind::Nil
                                | Kind::TrueE
                                | Kind::FalseE
                                | Kind::Name { .. }
                        ) {
                            return Some(expr.clone());
                        }
                    }
                    Kind::Call { func, args } => {
                        if is_fold_lib("bit32") {
                            if let Kind::Index { obj, key } = &*func.k() {
                                if let (Kind::Name { var: None, name }, Kind::Str(key_s)) =
                                    (&*obj.k(), &*key.k())
                                {
                                    if &**name == "bit32"
                                        && args.iter().all(|a| matches!(&*a.k(), Kind::Number(_)))
                                    {
                                        let vals: Vec<Num> = args
                                            .iter()
                                            .map(|a| match &*a.k() {
                                                Kind::Number(n) => n.to_num(),
                                                _ => unreachable!(),
                                            })
                                            .collect();
                                        if let Some(v) =
                                            crate::ir::bit32fold::bit32_eval(key_s, &vals)
                                        {
                                            changed2.set(true);
                                            return Some(ast::Number(v));
                                        }
                                    }
                                }
                            }
                        }
                        if let Kind::Name { var: None, name } = &*func.k() {
                            if &**name == "tonumber"
                                && args.len() == 1
                                && matches!(&*args[0].k(), Kind::Number(_))
                            {
                                changed2.set(true);
                                return Some(args[0].clone());
                            }
                        }
                    }
                    _ => {}
                }
                None
            };
            rewrite_block(&stats, &mut fnr);
            let term = b.borrow().term.clone();
            if let Some(t) = term {
                b.borrow_mut().term = Some(rewrite_term(&t, &mut fnr));
            }
        }
        let stats = b.borrow().stats.clone();
        let n0 = stats.len();
        let kept: Vec<Node> = stats
            .into_iter()
            .filter(|st| {
                !matches!(&*st.k(), Kind::Assign { targets, exprs }
                    if targets.len() == 1
                        && exprs.len() == 1
                        && matches!(&*targets[0].k(), Kind::Name { var: Some(_), .. })
                        && matches!(&*exprs[0].k(), Kind::Name { var: Some(_), .. })
                        && opt_same_var(
                            match &*targets[0].k() { Kind::Name { var, .. } => var, _ => unreachable!() },
                            match &*exprs[0].k() { Kind::Name { var, .. } => var, _ => unreachable!() },
                        ))
            })
            .collect();
        if kept.len() != n0 {
            changed.set(true);
        }
        b.borrow_mut().stats = kept;
        let term = b.borrow().term.clone();
        if let Some(Term::Cond(cond, t, f2)) = term {
            if is_const(&cond) {
                let mut lk = |_n: &Node| -> Result<Value, MvError> { Err(MvError::NotConst) };
                if let Ok(v) = const_eval(&cond, &mut lk) {
                    let next = if truthy(&v) { t } else { f2 };
                    b.borrow_mut().term = Some(Term::Jump(next));
                    changed.set(true);
                }
            }
        }
    }
    changed.get()
}

// LeakD deobfuscator - leakd.fr

fn same_node_list(a: &[Node], b: &[Node]) -> bool {
    a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| _same_node(x, y))
}

fn same_var_list(a: &Option<Vec<Var>>, b: &Option<Vec<Var>>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(p, q)| Rc::ptr_eq(p, q))
        }
        _ => false,
    }
}

pub fn _same_node(a: &Node, b: &Node) -> bool {
    let ka = a.k();
    let kb = b.k();
    match (&*ka, &*kb) {
        (Kind::Nil, Kind::Nil)
        | (Kind::TrueE, Kind::TrueE)
        | (Kind::FalseE, Kind::FalseE)
        | (Kind::Vararg, Kind::Vararg)
        | (Kind::Break, Kind::Break)
        | (Kind::Continue, Kind::Continue) => true,
        (Kind::Number(x), Kind::Number(y)) => num_repr(&x.to_num()) == num_repr(&y.to_num()),
        (Kind::Str(x), Kind::Str(y)) => x == y,
        (Kind::Name { name: n1, var: v1 }, Kind::Name { name: n2, var: v2 }) => {
            n1 == n2 && opt_same_var(v1, v2)
        }
        (Kind::Function(_), _)
        | (_, Kind::Function(_))
        | (Kind::ClosureExpr(_), _)
        | (_, Kind::ClosureExpr(_)) => false,
        (Kind::Table(f1), Kind::Table(f2)) => {
            f1.len() == f2.len()
                && f1.iter().zip(f2.iter()).all(|(x, y)| {
                    x.0 == y.0
                        && x.1.is_none() == y.1.is_none()
                        && match (&x.1, &y.1) {
                            (Some(p), Some(q)) => _same_node(p, q),
                            _ => true,
                        }
                        && _same_node(&x.2, &y.2)
                })
        }
        (
            Kind::BinOp {
                op: o1,
                left: l1,
                right: r1,
            },
            Kind::BinOp {
                op: o2,
                left: l2,
                right: r2,
            },
        ) => o1 == o2 && _same_node(l1, l2) && _same_node(r1, r2),
        (
            Kind::UnOp {
                op: o1,
                operand: e1,
            },
            Kind::UnOp {
                op: o2,
                operand: e2,
            },
        ) => o1 == o2 && _same_node(e1, e2),
        (Kind::Index { obj: o1, key: k1 }, Kind::Index { obj: o2, key: k2 }) => {
            _same_node(o1, o2) && _same_node(k1, k2)
        }
        (Kind::Call { func: f1, args: a1 }, Kind::Call { func: f2, args: a2 }) => {
            _same_node(f1, f2) && same_node_list(a1, a2)
        }
        (Kind::Method(d1), Kind::Method(d2)) => {
            d1.name == d2.name && _same_node(&d1.obj, &d2.obj) && same_node_list(&d1.args, &d2.args)
        }
        (Kind::Paren { expr: e1 }, Kind::Paren { expr: e2 }) => _same_node(e1, e2),
        (Kind::IfExpr(d1), Kind::IfExpr(d2)) => {
            same_node_list(&d1.conds, &d2.conds)
                && same_node_list(&d1.values, &d2.values)
                && _same_node(&d1.orelse, &d2.orelse)
        }
        (Kind::Local(l1), Kind::Local(l2)) => {
            l1.names == l2.names
                && same_node_list(&l1.exprs, &l2.exprs)
                && l1.attribs == l2.attribs
                && same_var_list(&l1.vars, &l2.vars)
        }
        (
            Kind::Assign {
                targets: t1,
                exprs: e1,
            },
            Kind::Assign {
                targets: t2,
                exprs: e2,
            },
        ) => same_node_list(t1, t2) && same_node_list(e1, e2),
        (
            Kind::CompoundAssign {
                op: o1,
                target: t1,
                expr: e1,
            },
            Kind::CompoundAssign {
                op: o2,
                target: t2,
                expr: e2,
            },
        ) => o1 == o2 && _same_node(t1, t2) && _same_node(e1, e2),
        (Kind::CallStat { call: c1 }, Kind::CallStat { call: c2 }) => _same_node(c1, c2),
        (Kind::Do { body: b1 }, Kind::Do { body: b2 }) => same_node_list(b1, b2),
        (Kind::While { cond: c1, body: b1 }, Kind::While { cond: c2, body: b2 }) => {
            _same_node(c1, c2) && same_node_list(b1, b2)
        }
        (Kind::Repeat { body: b1, cond: c1 }, Kind::Repeat { body: b2, cond: c2 }) => {
            same_node_list(b1, b2) && _same_node(c1, c2)
        }
        (Kind::If(s1), Kind::If(s2)) => {
            same_node_list(&s1.tests, &s2.tests)
                && s1.blocks.len() == s2.blocks.len()
                && s1
                    .blocks
                    .iter()
                    .zip(s2.blocks.iter())
                    .all(|(x, y)| same_node_list(x, y))
                && match (&s1.orelse, &s2.orelse) {
                    (None, None) => true,
                    (Some(x), Some(y)) => same_node_list(x, y),
                    _ => false,
                }
        }
        (Kind::NumFor(s1), Kind::NumFor(s2)) => {
            s1.var == s2.var
                && _same_node(&s1.start, &s2.start)
                && _same_node(&s1.stop, &s2.stop)
                && match (&s1.step, &s2.step) {
                    (None, None) => true,
                    (Some(x), Some(y)) => _same_node(x, y),
                    _ => false,
                }
                && same_node_list(&s1.body, &s2.body)
                && same_var_list(&s1.vars, &s2.vars)
        }
        (Kind::GenFor(s1), Kind::GenFor(s2)) => {
            s1.names == s2.names
                && same_node_list(&s1.exprs, &s2.exprs)
                && same_node_list(&s1.body, &s2.body)
                && same_var_list(&s1.vars, &s2.vars)
        }
        (
            Kind::FunctionStat {
                target: t1,
                func: f1,
                is_method: m1,
            },
            Kind::FunctionStat {
                target: t2,
                func: f2,
                is_method: m2,
            },
        ) => m1 == m2 && _same_node(t1, t2) && _same_node(f1, f2),
        (Kind::LocalFunction(s1), Kind::LocalFunction(s2)) => {
            s1.name == s2.name
                && _same_node(&s1.func, &s2.func)
                && same_var_list(&s1.vars, &s2.vars)
        }
        (Kind::Return { exprs: e1 }, Kind::Return { exprs: e2 }) => same_node_list(e1, e2),
        (Kind::Goto { label: l1 }, Kind::Goto { label: l2 }) => l1 == l2,
        (Kind::Label { label: l1 }, Kind::Label { label: l2 }) => l1 == l2,
        (Kind::Comment { text: t1 }, Kind::Comment { text: t2 }) => t1 == t2,
        (Kind::MultiRef { var: v1 }, Kind::MultiRef { var: v2 }) => Rc::ptr_eq(v1, v2),
        (Kind::SelectN { var: v1, index: i1 }, Kind::SelectN { var: v2, index: i2 }) => {
            Rc::ptr_eq(v1, v2) && i1 == i2
        }
        (Kind::MultiAssign { var: v1, expr: e1 }, Kind::MultiAssign { var: v2, expr: e2 }) => {
            Rc::ptr_eq(v1, v2) && _same_node(e1, e2)
        }
        (
            Kind::SetListMulti {
                table: t1,
                index: i1,
                expr: e1,
            },
            Kind::SetListMulti {
                table: t2,
                index: i2,
                expr: e2,
            },
        ) => _same_node(t1, t2) && _same_node(i1, i2) && _same_node(e1, e2),
        (Kind::Close { var: v1 }, Kind::Close { var: v2 }) => _same_node(v1, v2),
        _ => false,
    }
}

pub fn _reaches_any(start: &Block, targets: &[Block]) -> bool {
    let ids: HashSet<u64> = targets.iter().map(|t| t.borrow().id).collect();
    let mut seen: HashSet<u64> = HashSet::new();
    let mut stack: Vec<Block> = start.borrow().succs();
    while let Some(b) = stack.pop() {
        let bid = b.borrow().id;
        if ids.contains(&bid) {
            return true;
        }
        if !seen.insert(bid) {
            continue;
        }
        let succs = b.borrow().succs();
        stack.extend(succs);
    }
    false
}

pub fn sink_common_tails(f: &FuncRef) -> bool {
    let mut changed = false;
    let blocks = {
        let mut fd = f.borrow_mut();
        match &mut fd.cfg {
            Some(c) => c.compute_preds(),
            None => return false,
        }
    };
    let entry = {
        let fd = f.borrow();
        match &fd.cfg {
            Some(c) => c.entry.clone(),
            None => return false,
        }
    };
    for j in &blocks {
        let preds = j.borrow().preds.clone();
        if preds.len() < 2 || Rc::ptr_eq(j, &entry) {
            continue;
        }
        let unique: HashSet<u64> = preds.iter().map(|p| p.borrow().id).collect();
        if unique.len() != preds.len() {
            continue;
        }
        let mut bad = false;
        for p in &preds {
            if Rc::ptr_eq(p, j) {
                bad = true;
                break;
            }
            match p.borrow().term.clone() {
                Some(Term::Jump(t)) if Rc::ptr_eq(&t, j) => {}
                _ => {
                    bad = true;
                    break;
                }
            }
        }
        if bad {
            continue;
        }
        if _reaches_any(j, &preds) {
            continue;
        }
        loop {
            let mut all_nonempty = true;
            for p in &preds {
                if p.borrow().stats.is_empty() {
                    all_nonempty = false;
                    break;
                }
            }
            if !all_nonempty {
                break;
            }
            let s0 = preds[0].borrow().stats.last().unwrap().clone();
            if !matches!(&*s0.k(), Kind::Assign { .. }) {
                break;
            }
            let mut same = true;
            for p in &preds[1..] {
                let other = p.borrow().stats.last().unwrap().clone();
                if !_same_node(&s0, &other) {
                    same = false;
                    break;
                }
            }
            if !same {
                break;
            }
            for p in &preds {
                p.borrow_mut().stats.pop();
            }
            j.borrow_mut().stats.insert(0, s0);
            changed = true;
        }
    }
    changed
}

pub fn andor(f: &FuncRef) -> bool {
    let mut changed = false;
    let blocks = {
        let mut fd = f.borrow_mut();
        match &mut fd.cfg {
            Some(c) => c.compute_preds(),
            None => return false,
        }
    };
    for a in &blocks {
        let (c0, tblk, fblk) = match a.borrow().term.clone() {
            Some(Term::Cond(c, t, f)) => (c, t, f),
            _ => continue,
        };
        let (c, neg) = match &*c0.k() {
            Kind::UnOp { op, operand }
                if *op == "not" && matches!(&*operand.k(), Kind::Name { .. }) =>
            {
                (operand.clone(), true)
            }
            _ => (c0.clone(), false),
        };
        let x = match &*c.k() {
            Kind::Name { var: Some(v), .. } => v.clone(),
            _ => continue,
        };
        for side in 0..2usize {
            let (mut other, mut m) = if side == 0 {
                (fblk.clone(), tblk.clone())
            } else {
                (tblk.clone(), fblk.clone())
            };
            if neg {
                std::mem::swap(&mut other, &mut m);
            }
            let b = other;
            if Rc::ptr_eq(&b, &m) || Rc::ptr_eq(&b, a) {
                continue;
            }
            if b.borrow().preds.len() != 1 {
                continue;
            }
            match b.borrow().term.clone() {
                Some(Term::Jump(jb)) if Rc::ptr_eq(&jb, &m) => {}
                _ => continue,
            }
            let bstats = b.borrow().stats.clone();
            let real: Vec<Node> = bstats
                .iter()
                .filter(|s| !matches!(&*s.k(), Kind::Close { .. }))
                .cloned()
                .collect();
            if real.len() != 1 {
                continue;
            }
            let st = real[0].clone();
            let closes: Vec<Node> = bstats
                .iter()
                .filter(|s| matches!(&*s.k(), Kind::Close { .. }))
                .cloned()
                .collect();
            let (targets, exprs) = match &*st.k() {
                Kind::Assign { targets, exprs } => (targets.clone(), exprs.clone()),
                _ => continue,
            };
            if targets.len() != 1 || exprs.len() != 1 {
                continue;
            }
            let tg = targets[0].clone();
            let tgvar = match &*tg.k() {
                Kind::Name { var: Some(v), .. } => v.clone(),
                _ => continue,
            };
            let mut xv = x.clone();
            if !Rc::ptr_eq(&tgvar, &x) {
                let mut last: Option<Node> = None;
                let astats = a.borrow().stats.clone();
                for st0 in astats.iter().rev() {
                    let (is_copy, stop_here) = {
                        let k0 = st0.k();
                        let mut is_copy = false;
                        if let Kind::Assign {
                            targets: t0,
                            exprs: e0,
                        } = &*k0
                        {
                            if t0.len() == 1 && e0.len() == 1 {
                                if let Kind::Name { var: Some(v), .. } = &*t0[0].k() {
                                    if Rc::ptr_eq(v, &tgvar) {
                                        is_copy = true;
                                    }
                                }
                            }
                        }
                        let mut stop = matches!(
                            &*k0,
                            Kind::MultiAssign { .. }
                                | Kind::SetListMulti { .. }
                                | Kind::Close { .. }
                        );
                        if !stop {
                            for n in ast::walk(st0) {
                                match &*n.k() {
                                    Kind::Name { var: Some(v), .. }
                                        if Rc::ptr_eq(v, &x) || Rc::ptr_eq(v, &tgvar) =>
                                    {
                                        stop = true;
                                        break;
                                    }
                                    Kind::ClosureExpr(_) => {
                                        stop = true;
                                        break;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        (is_copy, stop)
                    };
                    if is_copy {
                        last = Some(st0.clone());
                        break;
                    }
                    if stop_here {
                        break;
                    }
                }
                let ok = match &last {
                    Some(l) => match &*l.k() {
                        Kind::Assign { exprs, .. } => {
                            exprs.len() == 1
                                && match &*exprs[0].k() {
                                    Kind::Name { var: Some(v), .. } => Rc::ptr_eq(v, &x),
                                    _ => false,
                                }
                        }
                        _ => false,
                    },
                    None => false,
                };
                if !ok {
                    continue;
                }
                xv = tgvar.clone();
            }
            let op = if side == 0 { "or" } else { "and" };
            let mut conflict = false;
            for cnode in &closes {
                if let Kind::Close { var } = &*cnode.k() {
                    if let Kind::Name { var: Some(v), .. } = &*var.k() {
                        if Rc::ptr_eq(v, &x) || Rc::ptr_eq(v, &xv) {
                            conflict = true;
                            break;
                        }
                    }
                }
            }
            if conflict {
                continue;
            }
            let name = var_name(&xv);
            a.borrow_mut().stats.push(ast::Assign(
                vec![ast::Name(&name, Some(xv.clone()))],
                vec![ast::BinOp(
                    op,
                    ast::Name(&name, Some(xv.clone())),
                    exprs[0].clone(),
                )],
            ));
            a.borrow_mut().term = Some(Term::Jump(m.clone()));
            if !closes.is_empty() {
                m.borrow_mut().stats.splice(0..0, closes.iter().cloned());
            }
            changed = true;
            break;
        }
        if changed {
            if let Some(cfg) = f.borrow_mut().cfg.as_mut() {
                cfg.compute_preds();
            }
        }
    }
    changed
}

// LeakD | leakd.fr

pub fn captured_webs(f: &Func) -> HashSet<u64> {
    f.webvars
        .iter()
        .filter(|w| w.borrow().info.as_ref().map_or(false, |i| i.captured))
        .map(|w| var_id(w))
        .collect()
}

fn collect_capture_ids(child: &FuncRef, web_ids: &HashSet<u64>, out: &mut HashSet<u64>) {
    let (cfg, body, children) = {
        let fd = child.borrow();
        (fd.cfg.clone(), fd.body.clone(), fd.children.clone())
    };
    let mut nodes: Vec<Node> = Vec::new();
    if let Some(cfg) = &cfg {
        for b in cfg.blocks() {
            let stats = b.borrow().stats.clone();
            for s in &stats {
                for e in stat_exprs(s) {
                    expr_vars(&e, &mut nodes);
                }
                match &*s.k() {
                    Kind::Assign { targets, .. } => {
                        for tg in targets.iter() {
                            if matches!(&*tg.k(), Kind::Name { .. }) {
                                nodes.push(tg.clone());
                            }
                        }
                    }
                    Kind::Close { var } => nodes.push(var.clone()),
                    _ => {}
                }
            }
            for e in term_exprs(&b) {
                expr_vars(&e, &mut nodes);
            }
        }
    } else if let Some(body) = &body {
        nodes.extend(ast::walk_block(body));
    }
    for n in nodes {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            let id = var_id(v);
            if web_ids.contains(&id) {
                out.insert(id);
            }
        }
    }
    for c in &children {
        collect_capture_ids(c, web_ids, out);
    }
}

fn analysis_func(fd: &Func) -> AnalysisFunc {
    let cfg = fd
        .cfg
        .clone()
        .unwrap_or_else(|| crate::ir::cfg::CFG::new(BlockData::new(Vec::new())));
    let mut af = AnalysisFunc::new(cfg);
    af.params = fd.params.clone();
    af.entry_defs = if fd.entry_defs.is_empty() {
        fd.params.clone()
    } else {
        fd.entry_defs.clone()
    };
    af.captured = fd.captured.clone();
    af.extern_vars = fd.extern_vars.clone();
    af.webvars = fd.webvars.clone();
    let mut cc: OrderedMap<Key, Vec<Var>> = OrderedMap::new();
    if !fd.closure_captures.is_empty() {
        for (key, vars) in &fd.closure_captures {
            cc.insert(Key::Id(*key), vars.clone());
        }
    } else {
        let web_ids: HashSet<u64> = fd.webvars.iter().map(|w| var_id(w)).collect();
        for c in &fd.children {
            let mut caps: HashSet<u64> = HashSet::new();
            collect_capture_ids(c, &web_ids, &mut caps);
            if caps.is_empty() {
                continue;
            }
            let key = match c.borrow().key {
                Some(k) => k,
                None => continue,
            };
            let vars: Vec<Var> = fd
                .webvars
                .iter()
                .filter(|w| caps.contains(&var_id(w)))
                .cloned()
                .collect();
            cc.insert(Key::Id(key), vars);
        }
    }
    af.closure_captures = cc;
    for c in &fd.children {
        let (key, has_children) = {
            let cb = c.borrow();
            (cb.key, !cb.children.is_empty())
        };
        af.add_child(key.map(Key::Id), has_children);
    }
    af
}

fn build_analysis(f: &FuncRef) -> Analysis {
    let (local, af) = {
        let fd = f.borrow();
        let af = analysis_func(&fd);
        let local = crate::ir::dataflow::local_vars_of(&af);
        (local, af)
    };
    let rf = Rc::new(RefCell::new(af));
    let mut an = Analysis::new(rf, local, None);
    an.build();
    an
}

pub fn optimise_opts(f: &FuncRef, max_rounds: usize, no_const: bool) {
    if f.borrow().cfg.is_none() {
        return;
    }
    let mut an: Option<Analysis> = None;
    for _ in 0..max_rounds {
        let simplified = {
            let mut fd = f.borrow_mut();
            fd.cfg.as_mut().map(|c| c.simplify()).unwrap_or(false)
        };
        if simplified {
            an = None;
        }
        let mut changed = false;
        if an.is_none() {
            an = Some(build_analysis(f));
        }
        {
            let a = an.as_ref().unwrap();
            if !no_const && const_prop(f, a) {
                changed = true;
            }
            if copy_prop(f, a) {
                changed = true;
            }
            if reverse_copy_prop(f, a) {
                changed = true;
            }
            if extern_copy_prop(f, a) {
                changed = true;
            }
        }
        if changed {
            an = Some(build_analysis(f));
        }
        let dead = dead_code(f, an.as_ref().unwrap());
        if dead {
            changed = true;
            an = Some(build_analysis(f));
        }
        let mut late = false;
        if drop_pure_callstats(f) {
            late = true;
        }
        if fold_exprs(f, an.as_ref().unwrap()) {
            late = true;
        }
        if crate::ir::tables::fold_table_ctors(f) {
            late = true;
        }
        if method_sugar(f) {
            late = true;
        }
        if !no_const && fold_constants(f) {
            late = true;
        }
        if sink_common_tails(f) {
            late = true;
        }
        if andor(f) {
            late = true;
        }
        if late {
            changed = true;
            an = None;
        }
        if !changed {
            break;
        }
    }
    if let Some(cfg) = f.borrow_mut().cfg.as_mut() {
        cfg.simplify();
    }
}

pub fn optimise(f: &FuncRef) {
    optimise_opts(f, 30, false);
}

pub fn optimise_no_const(f: &FuncRef) {
    optimise_opts(f, 30, true);
}

pub fn is_temp(v: &Var) -> bool {
    let d = v.borrow();
    match &d.info {
        Some(info) => match &info.orig {
            Some(orig) => &*orig.borrow().kind == "tmp",
            None => false,
        },
        None => &*d.kind == "tmp",
    }
}

// LeakD - made by prostone
