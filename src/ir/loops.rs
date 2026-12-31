// leakd.fr

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::py::Num;
use crate::decompile::decomp_util::{
    expr_vars, mkvar, rewrite_block, rewrite_term, stat_defs, stat_exprs, term_defs, term_exprs,
};
use crate::ir::cfg::{block, Block, Term, CFG};
use crate::ir::var::{same_var, var_id, var_name, FuncRef, Var, VarInfo};
use crate::syntax::ast::{self, Kind, Node};

fn name_of(e: &Node) -> Option<Var> {
    match &*e.k() {
        Kind::Name { var: Some(v), .. } => Some(v.clone()),
        _ => None,
    }
}

fn is_name(e: &Node) -> bool {
    name_of(e).is_some()
}

fn node_var(n: &Node) -> Option<Var> {
    match &*n.k() {
        Kind::Name { var: Some(v), .. } => Some(v.clone()),
        Kind::MultiRef { var } => Some(var.clone()),
        Kind::SelectN { var, .. } => Some(var.clone()),
        _ => None,
    }
}

fn is_close(st: &Node) -> bool {
    matches!(&*st.k(), Kind::Close { .. })
}

fn assign11(st: &Node) -> Option<(Node, Node)> {
    if let Kind::Assign { targets, exprs } = &*st.k() {
        if targets.len() == 1 && exprs.len() == 1 {
            return Some((targets[0].clone(), exprs[0].clone()));
        }
    }
    None
}

fn binop_parts(e: &Node) -> Option<(String, Node, Node)> {
    if let Kind::BinOp { op, left, right } = &*e.k() {
        Some(((*op).to_string(), left.clone(), right.clone()))
    } else {
        None
    }
}

fn unparen(e: &Node) -> Node {
    let mut x = e.clone();
    loop {
        let next = if let Kind::Paren { expr } = &*x.k() {
            Some(expr.clone())
        } else {
            None
        };
        match next {
            Some(n) => x = n,
            None => return x,
        }
    }
}

fn defs_has(defs: &[Var], v: &Var) -> bool {
    defs.iter().any(|d| same_var(d, v))
}

fn num_eq(a: &Num, b: &Num) -> bool {
    match (*a, *b) {
        (Num::Int(i), Num::Int(j)) => i == j,
        (Num::Float(x), Num::Float(y)) => x == y,
        (Num::Int(i), Num::Float(f)) | (Num::Float(f), Num::Int(i)) => {
            f.is_finite() && f.fract() == 0.0 && i == f as i128 && (f as i128) as f64 == f
        }
    }
}

fn take_cfg(f: &FuncRef) -> Option<CFG> {
    f.borrow_mut().cfg.take()
}

fn put_cfg(f: &FuncRef, cfg: CFG) {
    f.borrow_mut().cfg = Some(cfg);
}

pub fn gt0(e: &Node) -> Option<Var> {
    if let Some((op, left, right)) = binop_parts(e) {
        if op == ">" {
            if let Some(v) = name_of(&left) {
                if let Kind::Number(n) = &*right.k() {
                    if n.is_zero() {
                        return Some(v);
                    }
                }
            }
        }
        if op == "<" {
            if let Some(v) = name_of(&right) {
                if let Kind::Number(n) = &*left.k() {
                    if n.is_zero() {
                        return Some(v);
                    }
                }
            }
        }
    }
    None
}

pub fn not_le(e: &Node) -> Option<(Var, Var)> {
    if let Kind::UnOp { op, operand } = &*e.k() {
        if *op == "not" {
            let x = unparen(operand);
            if let Some((op, left, right)) = binop_parts(&x) {
                if op == "<=" {
                    if let (Some(a), Some(b)) = (name_of(&left), name_of(&right)) {
                        return Some((a, b));
                    }
                }
            }
        }
    }
    None
}

pub fn check(b: &Block) -> Option<((Var, Var), Block, Block)> {
    let (cond, x, y) = {
        let bd = b.borrow();
        if !bd.stats.is_empty() {
            return None;
        }
        match &bd.term {
            Some(Term::Cond(c, x, y)) => (c.clone(), x.clone(), y.clone()),
            _ => return None,
        }
    };
    let r = not_le(&cond)?;
    Some((r, x, y))
}

pub struct ForDiamond {
    pub i: Var,
    pub l: Var,
    pub s: Var,
    pub exit: Block,
    pub body: Block,
}

pub fn match_for_diamond(d: &Block) -> Option<ForDiamond> {
    let (cond, x, y) = match &d.borrow().term {
        Some(Term::Cond(c, x, y)) => (c.clone(), x.clone(), y.clone()),
        _ => return None,
    };
    let s = gt0(&cond)?;
    let ((i1, l1), ex1, bo1) = check(&x)?;
    let ((l2, i2), ex2, bo2) = check(&y)?;
    if !same_var(&i1, &i2)
        || !same_var(&l1, &l2)
        || !Rc::ptr_eq(&ex1, &ex2)
        || !Rc::ptr_eq(&bo1, &bo2)
    {
        return None;
    }
    Some(ForDiamond {
        i: i1,
        l: l1,
        s,
        exit: ex1,
        body: bo1,
    })
}

fn _increment(st: &Node, i: &Var, s: &Var) -> bool {
    if let Some((target, expr)) = assign11(st) {
        if let Some(tv) = name_of(&target) {
            if !same_var(&tv, i) {
                return false;
            }
            if let Some((op, left, right)) = binop_parts(&expr) {
                if op == "+" {
                    if let (Some(lv), Some(rv)) = (name_of(&left), name_of(&right)) {
                        return (same_var(&lv, i) && same_var(&rv, s))
                            || (same_var(&lv, s) && same_var(&rv, i));
                    }
                }
            }
        }
    }
    false
}

pub fn loop_body(header_succ: &Block, header: &Block, _blocks: &[Block]) -> Vec<Block> {
    let mut seen: HashSet<u64> = HashSet::new();
    seen.insert(header.borrow().id);
    let mut out = Vec::new();
    let mut stack = vec![header_succ.clone()];
    while let Some(b) = stack.pop() {
        let id = b.borrow().id;
        if seen.contains(&id) {
            continue;
        }
        seen.insert(id);
        out.push(b.clone());
        stack.extend(b.borrow().succs());
    }
    out
}

fn _natural(bo: &Block, latches: &[Block]) -> Vec<(u64, Block)> {
    let mut nodes: Vec<(u64, Block)> = vec![(bo.borrow().id, bo.clone())];
    let mut seen: HashSet<u64> = HashSet::new();
    seen.insert(bo.borrow().id);
    let mut stack: Vec<Block> = latches.to_vec();
    while let Some(x) = stack.pop() {
        let id = x.borrow().id;
        if seen.contains(&id) {
            continue;
        }
        seen.insert(id);
        nodes.push((id, x.clone()));
        stack.extend(x.borrow().preds.clone());
    }
    nodes
}

fn _fresh_loop_var(f: &FuncRef, i: &Var, body_blocks: &[Block]) -> Var {
    let v = mkvar(&var_name(i), "local");
    {
        let info = i.borrow().info.clone();
        let orig = match info {
            Some(inf) => inf.orig.clone(),
            None => Some(i.clone()),
        };
        v.borrow_mut().info = Some(Box::new(VarInfo {
            func: Some(f.clone()),
            captured: false,
            orig,
            discard: false,
        }));
    }
    {
        let mut fb = f.borrow_mut();
        if !fb.webvars.iter().any(|w| same_var(w, &v)) {
            fb.webvars.push(v.clone());
        }
    }

    let vname = var_name(&v);
    let vc = v.clone();
    let ic = i.clone();
    let mut fnc = |e: &Node| -> Option<Node> {
        if let Kind::Name { var: Some(x), .. } = &*e.k() {
            if Rc::ptr_eq(x, &ic) {
                return Some(ast::Name(&vname, Some(vc.clone())));
            }
        }
        None
    };
    for b in body_blocks {
        let stats = b.borrow().stats.clone();
        rewrite_block(&stats, &mut fnc);
        let t = b.borrow().term.clone();
        if let Some(t) = t {
            let nt = rewrite_term(&t, &mut fnc);
            b.borrow_mut().term = Some(nt);
        }
    }
    v
}

fn expr_reads_var(e: &Node, v: &Var) -> bool {
    let mut ns: Vec<Node> = Vec::new();
    expr_vars(e, &mut ns);
    ns.iter()
        .any(|n| node_var(n).map(|x| same_var(&x, v)).unwrap_or(false))
}

pub fn live_from(start: &Block, v: &Var, skip: &HashSet<u64>) -> bool {
    let mut seen: HashSet<u64> = HashSet::new();
    let mut stack = vec![start.clone()];
    while let Some(b) = stack.pop() {
        let id = b.borrow().id;
        if seen.contains(&id) || skip.contains(&id) {
            continue;
        }
        seen.insert(id);
        let mut killed = false;
        let stats = b.borrow().stats.clone();
        for st in &stats {
            if is_close(st) {
                continue;
            }
            for e in stat_exprs(st) {
                if expr_reads_var(&e, v) {
                    return true;
                }
            }
            if defs_has(&stat_defs(st), v) {
                killed = true;
                break;
            }
        }
        if killed {
            continue;
        }
        for e in term_exprs(&b) {
            if expr_reads_var(&e, v) {
                return true;
            }
        }
        if defs_has(&term_defs(&b), v) {
            continue;
        }
        stack.extend(b.borrow().succs());
    }
    false
}

fn _equal_at_end(d: &Block, x: &Var) -> Vec<Var> {
    let stats = d.borrow().stats.clone();
    let mut k0: i64 = -1;
    for (k, st) in stats.iter().enumerate() {
        if defs_has(&stat_defs(st), x) {
            k0 = k as i64;
        }
    }
    let mut out: Vec<Var> = vec![x.clone()];
    for st in &stats[(k0 + 1) as usize..] {
        let mut handled = false;
        if let Some((target, expr)) = assign11(st) {
            if let (Some(tv), Some(ev)) = (name_of(&target), name_of(&expr)) {
                if out.iter().any(|v| same_var(v, &ev)) {
                    if !out.iter().any(|v| same_var(v, &tv)) {
                        out.push(tv);
                    }
                    handled = true;
                }
            }
        }
        if handled {
            continue;
        }
        for v in stat_defs(st) {
            out.retain(|x| !same_var(x, &v));
        }
    }
    out
}

fn intersect_vars(a: &[Var], b: &[Var]) -> Vec<Var> {
    a.iter()
        .filter(|v| b.iter().any(|w| same_var(v, w)))
        .cloned()
        .collect()
}

pub fn recognise_numeric(f: &FuncRef) -> bool {
    let mut cfg = match take_cfg(f) {
        Some(c) => c,
        None => return false,
    };
    let changed = recognise_numeric_cfg(f, &mut cfg);
    put_cfg(f, cfg);
    changed
}

struct NGroup {
    i: Var,
    l: Var,
    s: Var,
    exit: Block,
    body: Block,
    blocks: Vec<Block>,
}

fn recognise_numeric_cfg(f: &FuncRef, cfg: &mut CFG) -> bool {
    let blocks = cfg.compute_preds();
    let mut index: HashMap<(u64, u64, u64, u64, u64), usize> = HashMap::new();
    let mut groups: Vec<NGroup> = Vec::new();
    for d in &blocks {
        if let Some(m) = match_for_diamond(d) {
            let key = (
                var_id(&m.i),
                var_id(&m.l),
                var_id(&m.s),
                m.exit.borrow().id,
                m.body.borrow().id,
            );
            match index.get(&key) {
                Some(&gi) => groups[gi].blocks.push(d.clone()),
                None => {
                    index.insert(key, groups.len());
                    groups.push(NGroup {
                        i: m.i,
                        l: m.l,
                        s: m.s,
                        exit: m.exit,
                        body: m.body,
                        blocks: vec![d.clone()],
                    });
                }
            }
        }
    }

    let captured: HashSet<u64> = f.borrow().captured.clone();
    let mut changed = false;
    for g in &groups {
        let latches: Vec<Block> = g
            .blocks
            .iter()
            .filter(|d| {
                let bd = d.borrow();
                match bd.stats.last() {
                    Some(st) => _increment(st, &g.i, &g.s),
                    None => false,
                }
            })
            .cloned()
            .collect();
        let preps: Vec<Block> = g
            .blocks
            .iter()
            .filter(|d| !latches.iter().any(|l| Rc::ptr_eq(l, *d)))
            .cloned()
            .collect();
        if preps.len() != 1 || latches.is_empty() {
            continue;
        }
        let p = preps[0].clone();
        let h = block(Vec::new());
        let nodes = _natural(&g.body, &latches);
        let node_ids: HashSet<u64> = nodes.iter().map(|(id, _)| *id).collect();
        let ex = g.exit.clone();
        if node_ids.contains(&p.borrow().id)
            || node_ids.contains(&ex.borrow().id)
            || captured.contains(&var_id(&g.i))
            || live_from(&ex, &g.i, &HashSet::new())
        {
            continue;
        }
        let body = loop_body(&g.body, &h, &blocks);
        let latch_ids: HashSet<u64> = latches.iter().map(|l| l.borrow().id).collect();
        let mut ok = true;
        for b in &body {
            let bid = b.borrow().id;
            if bid == ex.borrow().id {
                continue;
            }
            let stats = b.borrow().stats.clone();
            for (k, st) in stats.iter().enumerate() {
                if latch_ids.contains(&bid) && k == stats.len() - 1 {
                    continue;
                }
                if defs_has(&stat_defs(st), &g.i)
                    || defs_has(&stat_defs(st), &g.l)
                    || defs_has(&stat_defs(st), &g.s)
                {
                    ok = false;
                }
            }
            let tdefs = term_defs(b);
            if defs_has(&tdefs, &g.i) || defs_has(&tdefs, &g.l) || defs_has(&tdefs, &g.s) {
                ok = false;
            }
        }
        if !ok {
            continue;
        }

        for l in &latches {
            l.borrow_mut().stats.pop();
        }
        let body_blocks: Vec<Block> = nodes.iter().map(|(_, b)| b.clone()).collect();
        let loopvar = _fresh_loop_var(f, &g.i, &body_blocks);
        let mk = |v: &Var| ast::Name(&var_name(v), Some(v.clone()));
        h.borrow_mut().term = Some(Term::ForNum(Box::new((
            mk(&loopvar),
            vec![mk(&g.i), mk(&g.l), mk(&g.s)],
            g.body.clone(),
            ex.clone(),
        ))));
        p.borrow_mut().term = Some(Term::Jump(h.clone()));
        for l in &latches {
            l.borrow_mut().term = Some(Term::Jump(h.clone()));
        }
        changed = true;
    }
    if changed {
        cfg.compute_preds();
    }
    changed
}

// leakd.fr - by prostone

pub fn recognise_numeric_visible(f: &FuncRef) -> bool {
    let mut cfg = match take_cfg(f) {
        Some(c) => c,
        None => return false,
    };
    let changed = recognise_numeric_visible_cfg(f, &mut cfg);
    put_cfg(f, cfg);
    changed
}

fn recognise_numeric_visible_cfg(f: &FuncRef, cfg: &mut CFG) -> bool {
    let blocks = cfg.compute_preds();
    let mut index: HashMap<(u64, u64), usize> = HashMap::new();
    let mut groups: Vec<Vec<(Block, Var, Var, Var)>> = Vec::new();
    for d in &blocks {
        if let Some(m) = match_for_diamond(d) {
            let key = (m.exit.borrow().id, m.body.borrow().id);
            match index.get(&key) {
                Some(&gi) => groups[gi].push((d.clone(), m.i, m.l, m.s)),
                None => {
                    index.insert(key, groups.len());
                    groups.push(vec![(d.clone(), m.i, m.l, m.s)]);
                }
            }
        }
    }

    let mut changed = false;
    let captured: HashSet<u64> = f.borrow().captured.clone();
    for ds in &groups {
        if ds.len() != 2 {
            continue;
        }
        let mut latch: Option<(Block, Var, Var, usize, Var)> = None;
        let mut prep: Option<(Block, Var, Var, Var)> = None;
        let mut s_opt: Option<Var> = None;
        for (d, i, l, s) in ds {
            let stats = d.borrow().stats.clone();
            let k = stats.iter().position(|st| defs_has(&stat_defs(st), i));
            if let Some(k) = k {
                let st = &stats[k];
                let e = assign11(st).map(|(_, e)| e);
                if let Some(e) = e {
                    if let Some((op, left, right)) = binop_parts(&e) {
                        if op == "+" {
                            if let (Some(lv), Some(rv)) = (name_of(&left), name_of(&right)) {
                                if same_var(&rv, s) {
                                    latch = Some((d.clone(), i.clone(), l.clone(), k, lv));
                                    s_opt = Some(s.clone());
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            prep = Some((d.clone(), i.clone(), l.clone(), s.clone()));
        }
        let (latch, prep, s_var) = match (latch, prep, s_opt) {
            (Some(a), Some(b), Some(c)) => (a, b, c),
            _ => continue,
        };
        let (d_l, t, l_l, k_inc, j) = latch;
        let (d_p, i_p, l_p, s_p) = prep;

        if !same_var(&s_var, &s_p)
            && !_equal_at_end(&d_p, &s_p)
                .iter()
                .any(|v| same_var(v, &s_var))
        {
            continue;
        }
        let i_common = intersect_vars(&_equal_at_end(&d_p, &i_p), &_equal_at_end(&d_l, &t));
        let l_common = intersect_vars(&_equal_at_end(&d_p, &l_p), &_equal_at_end(&d_l, &l_l));
        if !i_common.iter().any(|v| same_var(v, &j)) || l_common.len() != 1 {
            continue;
        }
        let i_var = j.clone();
        let l_var = l_common[0].clone();
        let tail: Vec<Node> = d_l.borrow().stats[k_inc..].to_vec();
        let mut copies: Vec<Var> = Vec::new();
        let mut ok = true;
        for st in &tail[1..] {
            if let Some((target, expr)) = assign11(st) {
                if let (Some(tv), Some(ev)) = (name_of(&target), name_of(&expr)) {
                    if same_var(&ev, &t) {
                        copies.push(tv);
                        continue;
                    }
                }
            }
            ok = false;
        }
        if !ok || !copies.iter().any(|v| same_var(v, &i_var)) || copies.len() > 2 {
            continue;
        }
        let others: Vec<Var> = copies
            .iter()
            .filter(|v| !same_var(v, &i_var))
            .cloned()
            .collect();
        let vvar: Option<Var> = others.first().cloned();

        let m_p = match match_for_diamond(&d_p) {
            Some(m) => m,
            None => continue,
        };
        let ex = m_p.exit.clone();
        let bo = m_p.body.clone();
        let h = block(Vec::new());
        let mut nodes: Vec<(u64, Block)> = vec![(bo.borrow().id, bo.clone())];
        let mut nids: HashSet<u64> = HashSet::new();
        nids.insert(bo.borrow().id);
        let mut stack = vec![d_l.clone()];
        while let Some(x) = stack.pop() {
            let xid = x.borrow().id;
            if nids.contains(&xid) {
                continue;
            }
            nids.insert(xid);
            nodes.push((xid, x.clone()));
            stack.extend(x.borrow().preds.clone());
        }
        let body: Vec<Block> = nodes.iter().map(|(_, b)| b.clone()).collect();
        if nids.contains(&d_p.borrow().id) || nids.contains(&ex.borrow().id) {
            continue;
        }
        let ctl: HashSet<u64> = [&i_var, &l_var, &s_var, &t]
            .iter()
            .map(|v| var_id(v))
            .collect();
        for b in &body {
            let stats_all = b.borrow().stats.clone();
            let is_latch = Rc::ptr_eq(b, &d_l);
            let stats: &[Node] = if is_latch {
                &stats_all[..k_inc.min(stats_all.len())]
            } else {
                &stats_all[..]
            };
            for st in stats {
                if stat_defs(st).iter().any(|v| ctl.contains(&var_id(v))) {
                    ok = false;
                }
                if vvar.is_some() {
                    for e in stat_exprs(st) {
                        let mut ns: Vec<Node> = Vec::new();
                        expr_vars(&e, &mut ns);
                        if ns.iter().any(|n| {
                            node_var(n)
                                .map(|v| same_var(&v, &i_var) || same_var(&v, &t))
                                .unwrap_or(false)
                        }) {
                            ok = false;
                        }
                    }
                }
            }
            if !is_latch {
                if term_defs(b).iter().any(|v| ctl.contains(&var_id(v))) {
                    ok = false;
                }
                if vvar.is_some() {
                    for e in term_exprs(b) {
                        let mut ns: Vec<Node> = Vec::new();
                        expr_vars(&e, &mut ns);
                        if ns.iter().any(|n| {
                            node_var(n)
                                .map(|v| same_var(&v, &i_var) || same_var(&v, &t))
                                .unwrap_or(false)
                        }) {
                            ok = false;
                        }
                    }
                }
            }
        }
        if !ok {
            continue;
        }
        let mut loopvar = match &vvar {
            Some(v) => v.clone(),
            None => i_var.clone(),
        };
        if live_from(&ex, &i_var, &HashSet::new())
            || live_from(&ex, &t, &HashSet::new())
            || live_from(&ex, &loopvar, &HashSet::new())
        {
            continue;
        }
        if captured.contains(&var_id(&loopvar)) {
            let has_close = vvar.as_ref().map(|vv| {
                let stats = d_l.borrow().stats.clone();
                stats[..k_inc.min(stats.len())].iter().any(|st| {
                    if let Kind::Close { var } = &*st.k() {
                        name_of(var).map(|v| same_var(&v, vv)).unwrap_or(false)
                    } else {
                        false
                    }
                })
            });
            let has_close = has_close.unwrap_or(false);
            if vvar.is_none() || !has_close {
                continue;
            }
        }
        d_l.borrow_mut().stats.truncate(k_inc);
        if vvar.is_none() {
            loopvar = _fresh_loop_var(f, &i_var, &body);
        } else {
            let pstats = d_p.borrow().stats.clone();
            let mut reads: Vec<Node> = Vec::new();
            for st in &pstats {
                for e in stat_exprs(st) {
                    expr_vars(&e, &mut reads);
                }
            }
            let has_read = reads
                .iter()
                .any(|n| node_var(n).map(|v| same_var(&v, &loopvar)).unwrap_or(false));
            if !has_read {
                let vv = loopvar.clone();
                let kept: Vec<Node> = pstats
                    .iter()
                    .filter(|st| {
                        if let Some((target, expr)) = assign11(st) {
                            if let Some(tv) = name_of(&target) {
                                if same_var(&tv, &vv) {
                                    return !matches!(
                                        &*expr.k(),
                                        Kind::Name { .. } | Kind::Number(_) | Kind::Str(_)
                                    );
                                }
                            }
                        }
                        true
                    })
                    .cloned()
                    .collect();
                d_p.borrow_mut().stats = kept;
            }
        }
        let mk = |v: &Var| ast::Name(&var_name(v), Some(v.clone()));
        h.borrow_mut().term = Some(Term::ForNum(Box::new((
            mk(&loopvar),
            vec![mk(&i_var), mk(&l_var), mk(&s_var)],
            bo.clone(),
            ex.clone(),
        ))));
        d_p.borrow_mut().term = Some(Term::Jump(h.clone()));
        d_l.borrow_mut().term = Some(Term::Jump(h.clone()));
        changed = true;
    }
    if changed {
        cfg.compute_preds();
    }
    changed
}

pub struct Step {
    pub g: Var,
    pub s: Node,
    pub c: Node,
    pub results: Vec<Var>,
    pub copies: Vec<(Var, usize)>,
    pub exit: Block,
    pub body: Block,
    pub start: usize,
}

pub fn match_step(b: &Block) -> Option<Step> {
    let (mut c, t2, t3) = match &b.borrow().term {
        Some(Term::Cond(c, x, y)) => (c.clone(), x.clone(), y.clone()),
        _ => return None,
    };
    let stats = b.borrow().stats.clone();
    let neg: bool;
    let mut test_assignment: Option<Node> = None;
    if is_name(&c) {
        for st in stats.iter().rev() {
            if is_close(st) {
                continue;
            }
            if let Some((target, expr)) = assign11(st) {
                if let Some(tv) = name_of(&target) {
                    if name_of(&c).map(|cv| same_var(&cv, &tv)).unwrap_or(false) {
                        if let Some((op, left, right)) = binop_parts(&expr) {
                            if (op == "==" || op == "~=")
                                && is_name(&left)
                                && matches!(&*right.k(), Kind::Nil)
                            {
                                let succs = b.borrow().succs();
                                if !succs.iter().any(|s| live_from(s, &tv, &HashSet::new())) {
                                    c = expr;
                                    test_assignment = Some(st.clone());
                                }
                            }
                        }
                    }
                }
            }
            break;
        }
    }
    let tested: Var;
    if let Some((op, left, right)) = binop_parts(&c) {
        if (op == "==" || op == "~=") && matches!(&*right.k(), Kind::Nil) {
            tested = match name_of(&left) {
                Some(v) => v,
                None => return None,
            };
            neg = op == "~=";
        } else {
            return None;
        }
    } else {
        return None;
    }
    for i in (0..stats.len()).rev() {
        let st = &stats[i];
        if is_close(st) {
            continue;
        }
        let call = match &*st.k() {
            Kind::Assign { targets, exprs }
                if exprs.len() == 1
                    && matches!(&*exprs[0].k(), Kind::Call { .. })
                    && targets.iter().all(is_name) =>
            {
                match &*exprs[0].k() {
                    Kind::Call { .. } => Some((targets.clone(), exprs[0].clone())),
                    _ => None,
                }
            }
            _ => None,
        };
        if let Some((targets, callnode)) = call {
            let (func, args) = match &*callnode.k() {
                Kind::Call { func, args } => (func.clone(), args.clone()),
                _ => unreachable!(),
            };
            if !(is_name(&func) && args.len() == 2) {
                return None;
            }
            let results: Vec<Var> = targets.iter().filter_map(name_of).collect();
            let mut copies: Vec<(Var, usize)> = Vec::new();
            let mut alias: HashMap<u64, usize> = HashMap::new();
            for (k, v) in results.iter().enumerate() {
                alias.insert(var_id(v), k);
            }
            for st2 in &stats[i + 1..] {
                if let Some(ta) = &test_assignment {
                    if st2.id == ta.id {
                        continue;
                    }
                }
                if is_close(st2) {
                    let cv = match &*st2.k() {
                        Kind::Close { var } => name_of(var),
                        _ => None,
                    };
                    let bad = match &cv {
                        Some(v) => {
                            results.iter().any(|r| same_var(r, v))
                                || name_of(&func).map(|f| same_var(&f, v)).unwrap_or(false)
                                || args
                                    .iter()
                                    .any(|a| name_of(a).map(|av| same_var(&av, v)).unwrap_or(false))
                        }
                        None => false,
                    };
                    if bad {
                        return None;
                    }
                    continue;
                }
                if let Some((target, expr)) = assign11(st2) {
                    if let (Some(tv), Some(ev)) = (name_of(&target), name_of(&expr)) {
                        if let Some(&k) = alias.get(&var_id(&ev)) {
                            copies.push((tv.clone(), k));
                            alias.insert(var_id(&tv), k);
                            continue;
                        }
                    }
                }
                return None;
            }
            let mut first_aliases: HashSet<u64> = HashSet::new();
            if let Some(r0) = results.first() {
                first_aliases.insert(var_id(r0));
            }
            for (v, k) in &copies {
                if *k == 0 {
                    first_aliases.insert(var_id(v));
                }
            }
            if !first_aliases.contains(&var_id(&tested)) {
                return None;
            }
            let (exit_b, body_b) = if neg {
                (t3.clone(), t2.clone())
            } else {
                (t2.clone(), t3.clone())
            };
            let (g, s_node, c_node) = match (name_of(&func), args.get(0), args.get(1)) {
                (Some(g), Some(s), Some(c)) => (g, s.clone(), c.clone()),
                _ => return None,
            };
            return Some(Step {
                g,
                s: s_node,
                c: c_node,
                results,
                copies,
                exit: exit_b,
                body: body_b,
                start: i,
            });
        } else {
            let ok = match &*st.k() {
                Kind::Assign { targets, .. } => targets.len() == 1 && is_name(&targets[0]),
                _ => false,
            };
            if !ok {
                return None;
            }
        }
    }
    None
}

// prostone - leakd.fr

pub fn same_simple(a: &Node, b: &Node) -> bool {
    match (&*a.k(), &*b.k()) {
        (Kind::Name { name: na, var: va }, Kind::Name { name: nb, var: vb }) => {
            let vars_eq = match (va, vb) {
                (Some(x), Some(y)) => same_var(x, y),
                (None, None) => true,
                _ => false,
            };
            vars_eq && na == nb
        }
        (Kind::Number(x), Kind::Number(y)) => num_eq(&x.to_num(), &y.to_num()),
        (Kind::Str(x), Kind::Str(y)) => x == y,
        (Kind::Nil, Kind::Nil) | (Kind::TrueE, Kind::TrueE) | (Kind::FalseE, Kind::FalseE) => true,
        _ => false,
    }
}

fn _reach_within(start: &Block, stop: &Block) -> HashSet<u64> {
    let mut seen: HashSet<u64> = HashSet::new();
    let mut stack = vec![start.clone()];
    while let Some(b) = stack.pop() {
        if Rc::ptr_eq(&b, stop) {
            continue;
        }
        let id = b.borrow().id;
        if seen.contains(&id) {
            continue;
        }
        seen.insert(id);
        stack.extend(b.borrow().succs());
    }
    seen
}

pub fn simplify_known_conditions(cfg: &mut CFG) -> bool {
    let mut changed = false;
    for block in cfg.blocks() {
        let term = block.borrow().term.clone();
        let (cond, t2, t3) = match term {
            Some(Term::Cond(c, x, y)) => (c, x, y),
            _ => continue,
        };
        let cv = match name_of(&cond) {
            Some(v) => v,
            None => continue,
        };
        let mut targets = vec![t2, t3];
        for index in 0..2 {
            let mut target = targets[index].clone();
            let mut seen: HashSet<u64> = HashSet::new();
            loop {
                let (has_stats, tid) = {
                    let td = target.borrow();
                    (!td.stats.is_empty(), td.id)
                };
                if has_stats || seen.contains(&tid) {
                    break;
                }
                let tcond = match &target.borrow().term {
                    Some(Term::Cond(c, _, _)) => c.clone(),
                    _ => break,
                };
                seen.insert(tid);
                let mut condition = tcond;
                let not_operand = if let Kind::UnOp { op, operand } = &*condition.k() {
                    if *op == "not" {
                        Some(operand.clone())
                    } else {
                        None
                    }
                } else {
                    None
                };
                let inverted = not_operand.is_some();
                if let Some(operand) = not_operand {
                    condition = operand;
                }
                let same = name_of(&condition)
                    .map(|v| same_var(&v, &cv))
                    .unwrap_or(false);
                if !same {
                    break;
                }
                let truth = (index == 0) != inverted;
                let next = match &target.borrow().term {
                    Some(Term::Cond(_, x, y)) => {
                        if truth {
                            x.clone()
                        } else {
                            y.clone()
                        }
                    }
                    _ => break,
                };
                target = next;
            }
            if !Rc::ptr_eq(&target, &targets[index]) {
                targets[index] = target;
                changed = true;
            }
        }
        block.borrow_mut().term = Some(Term::Cond(cond, targets[0].clone(), targets[1].clone()));
    }
    if changed {
        cfg.simplify();
    }
    changed
}

pub fn recognise_generic(f: &FuncRef) -> bool {
    let mut cfg = match take_cfg(f) {
        Some(c) => c,
        None => return false,
    };
    let changed = recognise_generic_cfg(f, &mut cfg);
    put_cfg(f, cfg);
    changed
}

struct GItem {
    b: Block,
    m: Step,
}

struct GGroup {
    items: Vec<GItem>,
}

fn recognise_generic_cfg(f: &FuncRef, cfg: &mut CFG) -> bool {
    simplify_known_conditions(cfg);
    let blocks = cfg.compute_preds();
    let mut index: HashMap<(u64, u64, u64), usize> = HashMap::new();
    let mut groups: Vec<GGroup> = Vec::new();
    for b in &blocks {
        if let Some(m) = match_step(b) {
            let key = (var_id(&m.g), m.exit.borrow().id, m.body.borrow().id);
            match index.get(&key) {
                Some(&gi) => groups[gi].items.push(GItem { b: b.clone(), m }),
                None => {
                    index.insert(key, groups.len());
                    groups.push(GGroup {
                        items: vec![GItem { b: b.clone(), m }],
                    });
                }
            }
        }
    }
    let captured: HashSet<u64> = f.borrow().captured.clone();
    let mut changed = false;
    for group in &groups {
        let items = &group.items;
        let mut ctrl: Option<Var> = None;
        for it in items {
            if let Some(cv) = name_of(&it.m.c) {
                let hit = items.iter().any(|other| {
                    other
                        .m
                        .copies
                        .iter()
                        .any(|(v, k)| same_var(v, &cv) && *k == 0)
                });
                if hit {
                    ctrl = Some(cv);
                }
            }
        }
        let ctrl = match ctrl {
            Some(c) => c,
            None => continue,
        };
        let mut latches: Vec<&GItem> = items
            .iter()
            .filter(|it| {
                name_of(&it.m.c)
                    .map(|v| same_var(&v, &ctrl))
                    .unwrap_or(false)
            })
            .collect();
        let mut preps: Vec<&GItem> = items
            .iter()
            .filter(|it| {
                !name_of(&it.m.c)
                    .map(|v| same_var(&v, &ctrl))
                    .unwrap_or(false)
            })
            .collect();
        if preps.len() != 1 || latches.is_empty() {
            let inner = _reach_within(&items[0].m.body, &items[0].m.exit);
            latches = items
                .iter()
                .filter(|it| inner.contains(&it.b.borrow().id))
                .collect();
            preps = items
                .iter()
                .filter(|it| !inner.contains(&it.b.borrow().id))
                .collect();
            if preps.len() != 1 || latches.is_empty() {
                continue;
            }
        }
        let prep = preps[0];
        if !latches.iter().all(|it| same_simple(&it.m.s, &prep.m.s)) {
            continue;
        }
        let pm = &prep.m;
        let pb = &prep.b;
        let latch_blocks: Vec<Block> = latches.iter().map(|it| it.b.clone()).collect();
        let region = _natural(&pm.body, &latch_blocks);
        let region_ids: HashSet<u64> = region.iter().map(|(id, _)| *id).collect();
        if region_ids.contains(&pb.borrow().id)
            || region_ids.contains(&pm.exit.borrow().id)
            || live_from(&pm.exit, &ctrl, &HashSet::new())
        {
            continue;
        }
        let mut controls: HashSet<u64> = HashSet::new();
        controls.insert(var_id(&pm.g));
        controls.insert(var_id(&ctrl));
        if let Some(sv) = name_of(&pm.s) {
            controls.insert(var_id(&sv));
        }
        if captured.iter().any(|id| controls.contains(id)) {
            continue;
        }
        let mut latch_starts: HashMap<u64, usize> = HashMap::new();
        for it in &latches {
            latch_starts.insert(it.b.borrow().id, it.m.start);
        }
        let mut bad = false;
        for (bid, blk) in &region {
            let stats = blk.borrow().stats.clone();
            let limit = *latch_starts.get(bid).unwrap_or(&stats.len());
            for st in &stats[..limit.min(stats.len())] {
                if stat_defs(st).iter().any(|v| controls.contains(&var_id(v))) {
                    bad = true;
                }
            }
        }
        if bad {
            continue;
        }
        let n = items.iter().map(|it| it.m.results.len()).max().unwrap_or(0);
        let mut combined: Vec<&GItem> = Vec::new();
        combined.extend(latches.iter().copied());
        combined.extend(preps.iter().copied());
        let mut loopvars: Vec<Var> = Vec::new();
        for k in 0..n {
            let mut v: Option<Var> = None;
            for it in &combined {
                for (cv, kk) in &it.m.copies {
                    if *kk == k && !same_var(cv, &ctrl) {
                        v = Some(cv.clone());
                        break;
                    }
                }
                if v.is_some() {
                    break;
                }
            }
            if v.is_none() {
                let last_m = &combined[combined.len() - 1].m;
                if k < last_m.results.len() && !same_var(&last_m.results[k], &ctrl) {
                    let mut cand = if k < latches[0].m.results.len() {
                        Some(latches[0].m.results[k].clone())
                    } else {
                        None
                    };
                    if let Some(cv) = &cand {
                        if combined
                            .iter()
                            .any(|it| k < it.m.results.len() && !same_var(&it.m.results[k], cv))
                        {
                            cand = None;
                        }
                    }
                    v = cand;
                }
            }
            if v.is_none() {
                let name = if k == 0 {
                    "_".to_string()
                } else {
                    format!("v{}", k)
                };
                let nv = mkvar(&name, "local");
                nv.borrow_mut().info = Some(Box::new(VarInfo {
                    func: Some(f.clone()),
                    captured: false,
                    orig: Some(nv.clone()),
                    discard: false,
                }));
                {
                    let mut fb = f.borrow_mut();
                    if !fb.webvars.iter().any(|w| same_var(w, &nv)) {
                        fb.webvars.push(nv.clone());
                    }
                }
                v = Some(nv);
            }
            loopvars.push(v.unwrap());
        }
        let exit_b = pm.exit.clone();
        let body_b = pm.body.clone();
        let h = block(Vec::new());
        let mk = |v: &Var| ast::Name(&var_name(v), Some(v.clone()));
        h.borrow_mut().term = Some(Term::ForIn(Box::new((
            loopvars.iter().map(&mk).collect(),
            vec![mk(&pm.g), pm.s.clone(), mk(&ctrl)],
            body_b,
            exit_b,
        ))));
        let cexpr = pm.c.clone();
        let pstats = pb.borrow().stats.clone();
        let keep: Vec<Node> = pstats[pm.start.min(pstats.len())..]
            .iter()
            .filter(|st| is_close(st))
            .cloned()
            .collect();
        let premain: Vec<Node> = pstats[..pm.start.min(pstats.len())].to_vec();
        {
            let mut pd = pb.borrow_mut();
            pd.stats = premain;
            pd.stats.push(ast::Assign(vec![mk(&ctrl)], vec![cexpr]));
            pd.stats.extend(keep);
            pd.term = Some(Term::Jump(h.clone()));
        }
        for it in &latches {
            let b = &it.b;
            let stats = b.borrow().stats.clone();
            let keep: Vec<Node> = stats[it.m.start.min(stats.len())..]
                .iter()
                .filter(|st| is_close(st))
                .cloned()
                .collect();
            let remain: Vec<Node> = stats[..it.m.start.min(stats.len())].to_vec();
            let mut bd = b.borrow_mut();
            bd.stats = remain;
            bd.stats.extend(keep);
            bd.term = Some(Term::Jump(h.clone()));
        }
        changed = true;
    }
    if changed {
        cfg.compute_preds();
    }
    changed
}

fn _const_test(t: &Term) -> Option<(Node, Node, Block, Block)> {
    let (cond, x, y) = match t {
        Term::Cond(c, a, b) => (c.clone(), a.clone(), b.clone()),
        _ => return None,
    };
    let c = unparen(&cond);
    let not_operand = if let Kind::UnOp { op, operand } = &*c.k() {
        if *op == "not" {
            Some(unparen(operand))
        } else {
            None
        }
    } else {
        None
    };
    let neg = not_operand.is_some();
    let c = match not_operand {
        Some(operand) => operand,
        None => c,
    };
    if let Some((op, left, right)) = binop_parts(&c) {
        if op == "<=" {
            let (body, ex) = if neg { (y, x) } else { (x, y) };
            return Some((left, right, body, ex));
        }
    }
    None
}

pub fn recognise_numeric_const(f: &FuncRef) -> bool {
    let mut cfg = match take_cfg(f) {
        Some(c) => c,
        None => return false,
    };
    let changed = recognise_numeric_const_cfg(f, &mut cfg);
    put_cfg(f, cfg);
    changed
}

fn recognise_numeric_const_cfg(f: &FuncRef, cfg: &mut CFG) -> bool {
    let blocks = cfg.compute_preds();
    let mut changed = false;
    let captured: HashSet<u64> = f.borrow().captured.clone();
    for d in &blocks {
        let dterm = d.borrow().term.clone();
        let dterm = match dterm {
            Some(t) => t,
            None => continue,
        };
        let dstats = d.borrow().stats.clone();
        if dstats.is_empty() || !matches!(dterm, Term::Cond(..)) {
            continue;
        }
        let st = dstats.last().unwrap().clone();
        let (target, expr) = match assign11(&st) {
            Some(x) => x,
            None => continue,
        };
        let i_var = match name_of(&target) {
            Some(v) => v,
            None => continue,
        };
        let c = match binop_parts(&expr) {
            Some((op, left, right)) if op == "+" => match (&*right.k(), name_of(&left)) {
                (Kind::Number(n), Some(lv)) if !n.is_zero() => {
                    if !same_var(&lv, &i_var) {
                        continue;
                    }
                    n.to_num()
                }
                _ => continue,
            },
            _ => continue,
        };
        let m = match _const_test(&dterm) {
            Some(m) => m,
            None => continue,
        };
        let (a, b, bo, ex) = m;
        let (cnt, lim) = if c.as_f64() > 0.0 { (a, b) } else { (b, a) };
        let cnt_ok = name_of(&cnt).map(|v| same_var(&v, &i_var)).unwrap_or(false);
        let lim_is_var = name_of(&lim).is_some();
        let lim_is_num = matches!(&*lim.k(), Kind::Number(_));
        if !cnt_ok || !(lim_is_var || lim_is_num) {
            continue;
        }
        let l_var = lim.clone();
        let lvar_opt = name_of(&l_var);
        let nodes = _natural(&bo, std::slice::from_ref(d));
        let node_ids: HashSet<u64> = nodes.iter().map(|(id, _)| *id).collect();
        if node_ids.contains(&ex.borrow().id) {
            continue;
        }
        let preps: Vec<Block> = bo
            .borrow()
            .preds
            .iter()
            .filter(|p| !node_ids.contains(&p.borrow().id))
            .cloned()
            .collect();
        if preps.len() != 1 {
            continue;
        }
        let p = preps[0].clone();
        let pterm = match p.borrow().term.clone() {
            Some(t) => t,
            None => continue,
        };
        let mp = match _const_test(&pterm) {
            Some(m) => m,
            None => continue,
        };
        if !Rc::ptr_eq(&mp.2, &bo) || !Rc::ptr_eq(&mp.3, &ex) {
            continue;
        }
        let (pc, pl) = if c.as_f64() > 0.0 {
            (mp.0, mp.1)
        } else {
            (mp.1, mp.0)
        };
        if !same_simple(&pl, &l_var) {
            continue;
        }
        let pstats = p.borrow().stats.clone();
        let k = pstats
            .iter()
            .rposition(|s2| defs_has(&stat_defs(s2), &i_var));
        let k = match k {
            Some(k) => k,
            None => continue,
        };
        let sp = pstats[k].clone();
        let (_, start) = match assign11(&sp) {
            Some(x) => x,
            None => continue,
        };
        let pc_is_i = name_of(&pc).map(|v| same_var(&v, &i_var)).unwrap_or(false);
        if !same_simple(&pc, &start) && !pc_is_i {
            continue;
        }
        let mut bad = false;
        for s2 in &pstats[k + 1..] {
            let defs = stat_defs(s2);
            if defs_has(&defs, &i_var)
                || lvar_opt
                    .as_ref()
                    .map(|lv| defs_has(&defs, lv))
                    .unwrap_or(false)
            {
                bad = true;
            }
        }
        if bad {
            continue;
        }
        let l_captured = lvar_opt
            .as_ref()
            .map(|lv| captured.contains(&var_id(lv)))
            .unwrap_or(false);
        if captured.contains(&var_id(&i_var)) || l_captured {
            continue;
        }
        if live_from(&ex, &i_var, &HashSet::new()) {
            continue;
        }
        let mut ok = true;
        for (_, b2) in &nodes {
            let stats_all = b2.borrow().stats.clone();
            let stats: &[Node] = if Rc::ptr_eq(b2, d) {
                &stats_all[..stats_all.len().saturating_sub(1)]
            } else {
                &stats_all[..]
            };
            for s2 in stats {
                let defs = stat_defs(s2);
                if defs_has(&defs, &i_var)
                    || lvar_opt
                        .as_ref()
                        .map(|lv| defs_has(&defs, lv))
                        .unwrap_or(false)
                {
                    ok = false;
                }
            }
            if !Rc::ptr_eq(b2, d) {
                let tdefs = term_defs(b2);
                if defs_has(&tdefs, &i_var)
                    || lvar_opt
                        .as_ref()
                        .map(|lv| defs_has(&tdefs, lv))
                        .unwrap_or(false)
                {
                    ok = false;
                }
            }
        }
        if !ok {
            continue;
        }
        d.borrow_mut().stats.pop();
        let body_blocks: Vec<Block> = nodes.iter().map(|(_, b2)| b2.clone()).collect();
        let loopvar = _fresh_loop_var(f, &i_var, &body_blocks);
        let h = block(Vec::new());
        h.borrow_mut().term = Some(Term::ForNum(Box::new((
            ast::Name(&var_name(&loopvar), Some(loopvar.clone())),
            vec![
                ast::Name(&var_name(&i_var), Some(i_var.clone())),
                crate::syntax::ast::fresh_copy(&l_var),
                ast::Number(c),
            ],
            bo.clone(),
            ex.clone(),
        ))));
        p.borrow_mut().term = Some(Term::Jump(h.clone()));
        d.borrow_mut().term = Some(Term::Jump(h.clone()));
        changed = true;
        cfg.compute_preds();
    }
    if changed {
        cfg.compute_preds();
    }
    changed
}

pub fn recognise_loops(f: &FuncRef) -> bool {
    let a = recognise_generic(f);
    let b = recognise_numeric(f);
    let c = recognise_numeric_visible(f);
    let d = recognise_numeric_const(f);
    a || b || c || d
}

// Made by prostone - leakd.fr
