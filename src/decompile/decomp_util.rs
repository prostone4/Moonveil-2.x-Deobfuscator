// By LeakD - leakd.fr

use crate::ir::cfg::{Block, Term};
use crate::ir::var::{irvar, Var};
use crate::syntax::ast::{rewrite_stat, Kind, Node};

pub fn mkvar(name: &str, kind: &str) -> Var {
    irvar(name, kind, None, None)
}

pub fn expr_vars(e: &Node, out: &mut Vec<Node>) {
    let mut stack = vec![e.clone()];
    while let Some(n) = stack.pop() {
        let k = n.k();
        match &*k {
            Kind::Name { var: Some(_), .. } => out.push(n.clone()),
            Kind::MultiRef { .. } | Kind::SelectN { .. } => out.push(n.clone()),
            Kind::ClosureExpr(_) | Kind::Function(_) => continue,
            _ => stack.extend(k.children()),
        }
    }
}

pub fn has_call(e: &Node) -> bool {
    let mut stack = vec![e.clone()];
    while let Some(n) = stack.pop() {
        let k = n.k();
        match &*k {
            Kind::Call { .. } | Kind::Method { .. } => return true,
            Kind::Function(_) | Kind::ClosureExpr(_) => continue,
            _ => stack.extend(k.children()),
        }
    }
    false
}

pub fn closures_in(e: &Node, out: &mut Vec<Node>) {
    let mut stack = vec![e.clone()];
    while let Some(n) = stack.pop() {
        let k = n.k();
        match &*k {
            Kind::ClosureExpr(_) => {
                out.push(n.clone());
                continue;
            }
            Kind::Function(_) => continue,
            _ => stack.extend(k.children()),
        }
    }
}

pub fn stat_exprs(s: &Node) -> Vec<Node> {
    let k = s.k();
    match &*k {
        Kind::Assign { targets, exprs } => {
            let mut out = (**exprs).clone();
            for tg in targets.iter() {
                if let Kind::Index { obj, key } = &*tg.k() {
                    out.push(obj.clone());
                    out.push(key.clone());
                }
            }
            out
        }
        Kind::Local(l) => l.exprs.clone(),
        Kind::MultiAssign { expr, .. } => vec![expr.clone()],
        Kind::CallStat { call } => vec![call.clone()],
        Kind::SetListMulti { table, index, expr } => {
            vec![table.clone(), index.clone(), expr.clone()]
        }
        Kind::Close { .. } => vec![],
        Kind::Return { exprs } => exprs.clone(),
        _ => k.children(),
    }
}

pub fn term_exprs(b: &Block) -> Vec<Node> {
    match &b.borrow().term {
        Some(Term::Cond(e, _, _)) => vec![e.clone()],
        Some(Term::Ret(exprs)) => exprs.clone(),
        Some(Term::ForIn(t)) => t.1.clone(),
        Some(Term::ForNum(t)) => t.1.clone(),
        _ => vec![],
    }
}

pub fn term_defs(b: &Block) -> Vec<Var> {
    match &b.borrow().term {
        Some(Term::ForIn(t)) => {
            let (names, _, _, _) = &**t;
            names
                .iter()
                .filter_map(|n| match &*n.k() {
                    Kind::Name { var: Some(v), .. } => Some(v.clone()),
                    _ => None,
                })
                .collect()
        }
        Some(Term::ForNum(t)) => {
            let (v, _, _, _) = &**t;
            match &*v.k() {
                Kind::Name { var: Some(var), .. } => vec![var.clone()],
                _ => vec![],
            }
        }
        _ => vec![],
    }
}

pub fn stat_defs(s: &Node) -> Vec<Var> {
    let k = s.k();
    match &*k {
        Kind::Assign { targets, .. } => targets
            .iter()
            .filter_map(|tg| match &*tg.k() {
                Kind::Name { var: Some(v), .. } if crate::ir::var::is_ir(v) => Some(v.clone()),
                _ => None,
            })
            .collect(),
        Kind::Local(l) => l.vars.clone().unwrap_or_default(),
        Kind::MultiAssign { var, .. } => vec![var.clone()],
        _ => vec![],
    }
}

pub fn rewrite_term(t: &Term, f: &mut dyn FnMut(&Node) -> Option<Node>) -> Term {
    match t {
        Term::Cond(e, x, y) => {
            Term::Cond(crate::syntax::ast::rewrite_expr(e, f), x.clone(), y.clone())
        }
        Term::Ret(exprs) => Term::Ret(
            exprs
                .iter()
                .map(|x| crate::syntax::ast::rewrite_expr(x, f))
                .collect(),
        ),
        Term::ForIn(t) => {
            let (a, c, x, y) = &**t;
            Term::ForIn(Box::new((
                a.clone(),
                c.iter()
                    .map(|e| crate::syntax::ast::rewrite_expr(e, f))
                    .collect(),
                x.clone(),
                y.clone(),
            )))
        }
        Term::ForNum(t) => {
            let (v, c, x, y) = &**t;
            Term::ForNum(Box::new((
                v.clone(),
                c.iter()
                    .map(|e| crate::syntax::ast::rewrite_expr(e, f))
                    .collect(),
                x.clone(),
                y.clone(),
            )))
        }
        other => other.clone(),
    }
}

pub fn rewrite_stat_ir(s: &Node, f: &mut dyn FnMut(&Node) -> Option<Node>) {
    {
        let mut k = s.km();
        match &mut *k {
            Kind::MultiAssign { expr, .. } => {
                *expr = crate::syntax::ast::rewrite_expr(expr, f);
                return;
            }
            Kind::SetListMulti { table, index, expr } => {
                *table = crate::syntax::ast::rewrite_expr(table, f);
                *index = crate::syntax::ast::rewrite_expr(index, f);
                *expr = crate::syntax::ast::rewrite_expr(expr, f);
                return;
            }
            Kind::Close { .. } => return,
            _ => {}
        }
    }
    rewrite_stat(s, f);
}

pub fn rewrite_block(stats: &[Node], f: &mut dyn FnMut(&Node) -> Option<Node>) {
    for s in stats {
        rewrite_stat_ir(s, f);
    }
}

// Coded by prostone
