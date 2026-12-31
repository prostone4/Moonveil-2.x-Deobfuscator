// Made by LeakD

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::py::Int128;
use crate::common::py::Num;
use crate::decompile::decomp_util::{
    expr_vars, mkvar, stat_defs, stat_exprs, term_defs, term_exprs,
};
use crate::ir::var::{var_id, var_name, FuncRef, Var};
use crate::output::naming::{self, BlockRef, Slot};
use crate::syntax::ast::{self, Kind, MethodData, Node};

fn expr_vars_ir(e: &Node) -> Vec<Node> {
    let mut out = Vec::new();
    expr_vars(e, &mut out);
    out
}

pub fn loop_carried(f: &FuncRef) -> HashMap<u64, HashSet<u64>> {
    let blocks = {
        let mut fd = f.borrow_mut();
        let cfg = fd.cfg.as_mut().expect("loop_carried: function has no CFG");
        cfg.compute_preds()
    };
    let mut use_: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut defs: HashMap<u64, HashSet<u64>> = HashMap::new();
    for b in &blocks {
        let bid = b.borrow().id;
        let mut u: HashSet<u64> = HashSet::new();
        let mut d: HashSet<u64> = HashSet::new();
        for e in term_exprs(b) {
            for n in expr_vars_ir(&e) {
                if let Kind::Name { var: Some(v), .. } = &*n.k() {
                    if crate::ir::var::is_ir(v) {
                        u.insert(var_id(v));
                    }
                }
            }
        }
        {
            let bd = b.borrow();
            for s in bd.stats.iter().rev() {
                let sd: Vec<u64> = stat_defs(s).iter().map(var_id).collect();
                for id in &sd {
                    u.remove(id);
                }
                d.extend(sd.iter().copied());
                for e in stat_exprs(s) {
                    for n in expr_vars_ir(&e) {
                        match &*n.k() {
                            Kind::Name { var: Some(v), .. } if crate::ir::var::is_ir(v) => {
                                u.insert(var_id(v));
                            }
                            Kind::MultiRef { var } => {
                                u.insert(var_id(var));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        for v in term_defs(b) {
            d.insert(var_id(&v));
        }
        use_.insert(bid, u);
        defs.insert(bid, d);
    }
    let mut live_in: HashMap<u64, HashSet<u64>> = blocks
        .iter()
        .map(|b| (b.borrow().id, HashSet::new()))
        .collect();
    let mut live_out: HashMap<u64, HashSet<u64>> = blocks
        .iter()
        .map(|b| (b.borrow().id, HashSet::new()))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for b in blocks.iter().rev() {
            let bid = b.borrow().id;
            let mut out: HashSet<u64> = HashSet::new();
            let succs = b.borrow().succs();
            for s in succs {
                let sid = s.borrow().id;
                if let Some(li) = live_in.get(&sid) {
                    out.extend(li.iter().copied());
                }
            }
            let mut inn = use_.get(&bid).cloned().unwrap_or_default();
            let empty = HashSet::new();
            let d = defs.get(&bid).unwrap_or(&empty);
            for id in &out {
                if !d.contains(id) {
                    inn.insert(*id);
                }
            }
            if inn != *live_in.get(&bid).unwrap() || out != *live_out.get(&bid).unwrap() {
                live_in.insert(bid, inn);
                live_out.insert(bid, out);
                changed = true;
            }
        }
    }
    live_in
}

#[derive(Clone)]
pub struct RefRec {
    pub path: Vec<PathEntry>,
    pub stmt: Node,
    pub node: Node,
    pub is_def: bool,
    pub inner: bool,
}

#[derive(Clone)]
pub struct PathEntry {
    pub key: naming::ListKey,
    pub block: BlockRef,
    pub index: usize,
    pub stmt: Option<Node>,
}

pub struct RefTable {
    pub entries: Vec<(Var, Vec<RefRec>)>,
    index: HashMap<u64, usize>,
}

impl RefTable {
    pub fn new() -> RefTable {
        RefTable {
            entries: Vec::new(),
            index: HashMap::new(),
        }
    }

    fn add(&mut self, v: &Var, r: RefRec) {
        let id = var_id(v);
        if let Some(pos) = self.index.get(&id) {
            self.entries[*pos].1.push(r);
            return;
        }
        self.entries.push((v.clone(), vec![r]));
        let pos = self.entries.len() - 1;
        self.index.insert(id, pos);
    }
}

fn is_expr_kind(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Nil
            | Kind::TrueE
            | Kind::FalseE
            | Kind::Number(_)
            | Kind::Str(_)
            | Kind::Vararg
            | Kind::Function(_)
            | Kind::Table(_)
            | Kind::BinOp { .. }
            | Kind::UnOp { .. }
            | Kind::Name { .. }
            | Kind::Index { .. }
            | Kind::Call { .. }
            | Kind::Method { .. }
            | Kind::Paren { .. }
            | Kind::IfExpr { .. }
            | Kind::MultiRef { .. }
            | Kind::SelectN { .. }
            | Kind::ClosureExpr(_)
    )
}

fn expr_refs(e: &Node, owned: &HashSet<u64>, refs: &mut RefTable, p: &[PathEntry], stmt: &Node) {
    for n in ast::walk(e) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if owned.contains(&var_id(v)) {
                refs.add(
                    v,
                    RefRec {
                        path: p.to_vec(),
                        stmt: stmt.clone(),
                        node: n.clone(),
                        is_def: false,
                        inner: false,
                    },
                );
            }
        }
    }
}

fn if_block_ref(s: &Node, i: usize) -> BlockRef {
    BlockRef {
        owner: Some(s.clone()),
        slot: Slot::IfBlock(i),
    }
}

fn if_else_ref(s: &Node) -> BlockRef {
    BlockRef {
        owner: Some(s.clone()),
        slot: Slot::IfElse,
    }
}

fn body_ref(s: &Node, slot: Slot) -> BlockRef {
    BlockRef {
        owner: Some(s.clone()),
        slot,
    }
}

fn collect_refs_path(
    body: &[Node],
    owned: &HashSet<u64>,
    refs: &mut RefTable,
    path: &mut Vec<PathEntry>,
    block: &BlockRef,
) {
    for (i, s) in body.iter().enumerate() {
        path.push(PathEntry {
            key: block.key(),
            block: block.clone(),
            index: i,
            stmt: Some(s.clone()),
        });
        let kind = s.k();
        match &*kind {
            Kind::If(st) => {
                let tests = st.tests.clone();
                let blocks = st.blocks.clone();
                let orelse = st.orelse.clone();
                drop(kind);
                for c in &tests {
                    expr_refs(c, owned, refs, path, s);
                }
                for (bi, b) in blocks.iter().enumerate() {
                    let br = if_block_ref(s, bi);
                    collect_refs_path(b, owned, refs, path, &br);
                }
                if let Some(o) = &orelse {
                    let br = if_else_ref(s);
                    collect_refs_path(o, owned, refs, path, &br);
                }
                path.pop();
                continue;
            }
            Kind::While { cond, body } => {
                let cond = cond.clone();
                let b = body.clone();
                drop(kind);
                expr_refs(&cond, owned, refs, path, s);
                let br = body_ref(s, Slot::WhileBody);
                collect_refs_path(&b, owned, refs, path, &br);
                path.pop();
                continue;
            }
            Kind::Repeat { body, cond } => {
                let b = body.clone();
                let cond = cond.clone();
                drop(kind);
                let br = body_ref(s, Slot::RepeatBody);
                collect_refs_path(&b, owned, refs, path, &br);
                let mut p2 = path.clone();
                p2.push(PathEntry {
                    key: br.key(),
                    block: br.clone(),
                    index: b.len(),
                    stmt: None,
                });
                expr_refs(&cond, owned, refs, &p2, s);
                path.pop();
                continue;
            }
            Kind::NumFor(st) => {
                let exprs: Vec<Node> = {
                    let mut v = vec![st.start.clone(), st.stop.clone()];
                    if let Some(x) = &st.step {
                        v.push(x.clone());
                    }
                    v
                };
                let b = st.body.clone();
                drop(kind);
                for e in &exprs {
                    expr_refs(e, owned, refs, path, s);
                }
                let br = body_ref(s, Slot::NumForBody);
                collect_refs_path(&b, owned, refs, path, &br);
                path.pop();
                continue;
            }
            Kind::GenFor(st) => {
                let exprs = st.exprs.clone();
                let b = st.body.clone();
                drop(kind);
                for e in &exprs {
                    expr_refs(e, owned, refs, path, s);
                }
                let br = body_ref(s, Slot::GenForBody);
                collect_refs_path(&b, owned, refs, path, &br);
                path.pop();
                continue;
            }
            Kind::Do { body } => {
                let b = body.clone();
                drop(kind);
                let br = body_ref(s, Slot::DoBody);
                collect_refs_path(&b, owned, refs, path, &br);
                path.pop();
                continue;
            }
            _ => {}
        }
        match &*kind {
            Kind::Assign { targets, exprs } => {
                let targets = (**targets).clone();
                let exprs = (**exprs).clone();
                drop(kind);
                for tg in &targets {
                    if let Kind::Name { var, .. } = &*tg.k() {
                        if let Some(v) = var {
                            if owned.contains(&var_id(v)) {
                                refs.add(
                                    v,
                                    RefRec {
                                        path: path.clone(),
                                        stmt: s.clone(),
                                        node: tg.clone(),
                                        is_def: true,
                                        inner: false,
                                    },
                                );
                            }
                        }
                    } else {
                        expr_refs(tg, owned, refs, path, s);
                    }
                }
                for e in &exprs {
                    expr_refs(e, owned, refs, path, s);
                }
            }
            Kind::Local(l) => {
                let exprs = l.exprs.clone();
                drop(kind);
                for e in &exprs {
                    expr_refs(e, owned, refs, path, s);
                }
            }
            Kind::LocalFunction(lf) => {
                let func = lf.func.clone();
                drop(kind);
                expr_refs(&func, owned, refs, path, s);
            }
            _ => {
                let mut ex = Vec::new();
                for c in kind.children() {
                    if is_expr_kind(&c.k()) {
                        ex.push(c);
                    }
                }
                drop(kind);
                for e in &ex {
                    expr_refs(e, owned, refs, path, s);
                }
            }
        }
        path.pop();
    }
}

pub fn collect_refs(body: &[Node], owned: &HashSet<u64>, refs: &mut RefTable) {
    let root = BlockRef::root();
    collect_refs_path(body, owned, refs, &mut Vec::new(), &root);
}

pub fn common_block(refs: &[RefRec]) -> Option<(BlockRef, usize, usize)> {
    if refs.is_empty() {
        return None;
    }
    let paths: Vec<&Vec<PathEntry>> = refs.iter().map(|r| &r.path).collect();
    let mut level = 0usize;
    loop {
        let idxs: HashSet<usize> = paths.iter().map(|p| p[level].index).collect();
        if idxs.len() != 1 {
            break;
        }
        if paths.iter().any(|p| p.len() == level + 1) {
            break;
        }
        let nxt: HashSet<naming::ListKey> = paths.iter().map(|p| p[level + 1].key).collect();
        if nxt.len() != 1 {
            break;
        }
        level += 1;
    }
    let blk = paths[0][level].block.clone();
    let first = paths.iter().map(|p| p[level].index).min().unwrap();
    Some((blk, first, level))
}

// by prostone

fn webvars_add(f: &FuncRef, v: &Var) {
    let mut fd = f.borrow_mut();
    if !fd.webvars.iter().any(|x| Rc::ptr_eq(x, v)) {
        fd.webvars.push(v.clone());
    }
}

fn copy_info_orig(v: &Var, w: &Var) {
    let mut info = v.borrow().info.as_deref().cloned().unwrap_or_default();
    if info.orig.is_none() {
        info.orig = Some(v.clone());
    }
    w.borrow_mut().info = Some(Box::new(info));
}

fn loop_vars(n: &Node) -> Option<Vec<Var>> {
    match &*n.k() {
        Kind::NumFor(s) => Some(s.vars.clone().unwrap_or_default()),
        Kind::GenFor(s) => Some(s.vars.clone().unwrap_or_default()),
        _ => None,
    }
}

fn set_loop_var(n: &Node, k: usize, w: &Var) {
    match &mut *n.km() {
        Kind::NumFor(s) => {
            if let Some(vars) = &mut s.vars {
                if k < vars.len() {
                    vars[k] = w.clone();
                }
            }
        }
        Kind::GenFor(s) => {
            if let Some(vars) = &mut s.vars {
                if k < vars.len() {
                    vars[k] = w.clone();
                }
            }
        }
        _ => {}
    }
}

fn loop_body(n: &Node) -> Option<Vec<Node>> {
    match &*n.k() {
        Kind::While { body, .. } => Some(body.as_ref().clone()),
        Kind::Repeat { body, .. } => Some(body.as_ref().clone()),
        Kind::NumFor(s) => Some(s.body.clone()),
        Kind::GenFor(s) => Some(s.body.clone()),
        _ => None,
    }
}

fn is_loop_kind(k: &Kind) -> bool {
    matches!(
        k,
        Kind::While { .. } | Kind::Repeat { .. } | Kind::NumFor(_) | Kind::GenFor(_)
    )
}

pub fn split_loop_vars(f: &FuncRef, body: &[Node]) {
    let mut total: HashMap<u64, usize> = HashMap::new();
    for s in body {
        for n in ast::walk(s) {
            if let Kind::Name { var: Some(v), .. } = &*n.k() {
                *total.entry(var_id(v)).or_insert(0) += 1;
            }
        }
    }
    for n in ast::walk_block(body) {
        let vars = match loop_vars(&n) {
            Some(v) if !v.is_empty() => v,
            _ => continue,
        };
        let body_stats = match loop_body(&n) {
            Some(b) => b,
            None => continue,
        };
        let mut scope: Vec<Node> = Vec::new();
        for s in &body_stats {
            scope.extend(ast::walk(s));
        }
        let mut inside: HashMap<u64, usize> = HashMap::new();
        for m in &scope {
            if let Kind::Name { var: Some(v), .. } = &*m.k() {
                if vars.iter().any(|x| Rc::ptr_eq(x, v)) {
                    *inside.entry(var_id(v)).or_insert(0) += 1;
                }
            }
        }
        for (k, v) in vars.iter().enumerate() {
            let vid = var_id(v);
            let t = total.get(&vid).copied().unwrap_or(0);
            let ins = inside.get(&vid).copied().unwrap_or(0);
            if t == ins {
                continue;
            }
            let w = mkvar(&var_name(v), "local");
            copy_info_orig(v, &w);
            webvars_add(f, &w);
            for m in &scope {
                if let Kind::Name {
                    var: Some(mv),
                    name,
                } = &mut *m.km()
                {
                    if Rc::ptr_eq(mv, v) {
                        *mv = w.clone();
                        *name = var_name(&w).into();
                    }
                }
            }
            set_loop_var(&n, k, &w);
            total.insert(vid, t.saturating_sub(ins));
        }
    }
}

pub fn split_iteration_vars(
    f: &FuncRef,
    body: &[Node],
    closed: &crate::output::safety::Closed,
    live_in: &HashMap<u64, HashSet<u64>>,
) {
    let heads = header_map(f);
    let follows = follow_map(f);
    for s in ast::walk_block(body) {
        let k = s.k();
        if !is_loop_kind(&k) {
            continue;
        }
        drop(k);
        let h = match heads.get(&s.id) {
            Some(h) => *h,
            None => continue,
        };
        if !closed.headers.contains(&h) {
            continue;
        }
        let here_ids: HashSet<u64> = closed.in_loop(Some(h));
        if here_ids.is_empty() {
            continue;
        }
        let fo = follows.get(&s.id).cloned().flatten();
        let out: HashSet<u64> = fo
            .and_then(|id| live_in.get(&id))
            .cloned()
            .unwrap_or_default();
        let loop_body_stats = match loop_body(&s) {
            Some(b) => b,
            None => continue,
        };
        let mut assigned: Vec<Var> = Vec::new();
        for n in ast::walk_block(&loop_body_stats) {
            if let Kind::Assign { targets, .. } = &*n.k() {
                for tg in targets.iter() {
                    if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                        let id = var_id(v);
                        if !assigned.iter().any(|x| var_id(x) == id) {
                            assigned.push(v.clone());
                        }
                    }
                }
            }
        }
        let head: Vec<Node> = match &*s.k() {
            Kind::GenFor(st) => st.exprs.clone(),
            Kind::NumFor(st) => {
                let mut v = vec![st.start.clone(), st.stop.clone()];
                if let Some(x) = &st.step {
                    v.push(x.clone());
                }
                v
            }
            Kind::While { cond, .. } => vec![cond.clone()],
            _ => Vec::new(),
        };
        let mut in_head: HashSet<u64> = HashSet::new();
        for e in &head {
            for m in ast::walk(e) {
                if let Kind::Name { var: Some(v), .. } = &*m.k() {
                    in_head.insert(var_id(v));
                }
            }
        }
        let own_vars: Vec<u64> = loop_vars(&s)
            .unwrap_or_default()
            .iter()
            .map(var_id)
            .collect();
        let header_live = live_in.get(&h).cloned().unwrap_or_default();
        let mut cands: Vec<Var> = Vec::new();
        for v in assigned {
            let vid = var_id(&v);
            if !here_ids.contains(&vid) {
                continue;
            }
            if header_live.contains(&vid)
                || out.contains(&vid)
                || in_head.contains(&vid)
                || own_vars.contains(&vid)
            {
                continue;
            }
            cands.push(v);
        }
        for v in cands {
            let w = mkvar(&var_name(&v), "local");
            copy_info_orig(&v, &w);
            webvars_add(f, &w);
            for m in ast::walk_block(&loop_body_stats) {
                if let Kind::Name {
                    var: Some(mv),
                    name,
                } = &mut *m.km()
                {
                    if Rc::ptr_eq(mv, &v) {
                        *mv = w.clone();
                        *name = var_name(&w).into();
                    }
                }
                replace_var_field(&m, &v, &w);
            }
        }
    }
}

fn replace_var_field(m: &Node, v: &Var, w: &Var) {
    let mut k = m.km();
    match &mut *k {
        Kind::Local(l) => {
            if let Some(xs) = &mut l.vars {
                for x in xs.iter_mut() {
                    if Rc::ptr_eq(x, v) {
                        *x = w.clone();
                    }
                }
            }
        }
        Kind::LocalFunction(lf) => {
            if let Some(xs) = &mut lf.vars {
                for x in xs.iter_mut() {
                    if Rc::ptr_eq(x, v) {
                        *x = w.clone();
                    }
                }
            }
        }
        Kind::NumFor(s) => {
            if let Some(xs) = &mut s.vars {
                for x in xs.iter_mut() {
                    if Rc::ptr_eq(x, v) {
                        *x = w.clone();
                    }
                }
            }
        }
        Kind::GenFor(s) => {
            if let Some(xs) = &mut s.vars {
                for x in xs.iter_mut() {
                    if Rc::ptr_eq(x, v) {
                        *x = w.clone();
                    }
                }
            }
        }
        Kind::Function(f) => {
            if let Some(xs) = &mut f.pvars {
                for x in xs.iter_mut() {
                    if Rc::ptr_eq(x, v) {
                        *x = w.clone();
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_matching_vars(body: &[Node], ids: &HashSet<u64>, out: &mut Vec<Var>) {
    fn push(out: &mut Vec<Var>, ids: &HashSet<u64>, v: &Var) {
        if ids.contains(&var_id(v)) && !out.iter().any(|x| Rc::ptr_eq(x, v)) {
            out.push(v.clone());
        }
    }
    for n in ast::walk_block(body) {
        let k = n.k();
        match &*k {
            Kind::Name { var: Some(v), .. } => push(out, ids, v),
            Kind::Local(l) => {
                for v in l.vars.clone().unwrap_or_default() {
                    push(out, ids, &v);
                }
            }
            Kind::LocalFunction(lf) => {
                for v in lf.vars.clone().unwrap_or_default() {
                    push(out, ids, &v);
                }
            }
            Kind::NumFor(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    push(out, ids, &v);
                }
            }
            Kind::GenFor(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    push(out, ids, &v);
                }
            }
            Kind::Function(f) => {
                for v in f.pvars.clone().unwrap_or_default() {
                    push(out, ids, &v);
                }
            }
            _ => {}
        }
    }
}

pub fn snapshot_iteration_captures(
    f: &FuncRef,
    body: &[Node],
    closed: &crate::output::safety::Closed,
) {
    let heads = header_map(f);
    for loop_node in ast::walk_block(body) {
        let k = loop_node.k();
        if !is_loop_kind(&k) {
            continue;
        }
        drop(k);
        let header = match heads.get(&loop_node.id).copied() {
            Some(h) => h,
            None => continue,
        };
        let ids = match closed.snapshot_loops.get(&header) {
            Some(s) => s.clone(),
            None => continue,
        };
        let body_stats = match loop_body(&loop_node) {
            Some(b) => b,
            None => continue,
        };
        let mut vars: Vec<Var> = Vec::new();
        collect_matching_vars(&body_stats, &ids, &mut vars);
        for var in vars {
            let body_stats = match loop_body(&loop_node) {
                Some(b) => b,
                None => continue,
            };
            let mut matches: Vec<(usize, Node, Vec<Node>)> = Vec::new();
            for (i, statement) in body_stats.iter().enumerate() {
                let functions: Vec<Node> = own_nodes(std::slice::from_ref(statement))
                    .into_iter()
                    .filter(|n| {
                        if !matches!(&*n.k(), Kind::Function(_)) {
                            return false;
                        }
                        match &*n.k() {
                            Kind::Function(fun) => ast::walk_block(&fun.body).iter().any(|x| {
                                matches!(&*x.k(), Kind::Name { var: Some(v), .. } if Rc::ptr_eq(v, &var))
                            }),
                            _ => false,
                        }
                    })
                    .collect();
                if !functions.is_empty() {
                    matches.push((i, statement.clone(), functions));
                }
            }
            if matches.len() != 1 {
                continue;
            }
            let (index, statement, functions) = matches.remove(0);
            if !matches!(&*statement.k(), Kind::CallStat { .. }) {
                continue;
            }
            let bad = functions.iter().any(|fn_| {
                let fbody = match &*fn_.k() {
                    Kind::Function(fun) => fun.body.clone(),
                    _ => return false,
                };
                ast::walk_block(&fbody).iter().any(|n| match &*n.k() {
                    Kind::Assign { targets, .. } => targets.iter().any(|t| {
                        matches!(&*t.k(), Kind::Name { var: Some(v), .. } if Rc::ptr_eq(v, &var))
                    }),
                    Kind::CompoundAssign { target, .. } | Kind::FunctionStat { target, .. } => {
                        matches!(&*target.k(), Kind::Name { var: Some(v), .. } if Rc::ptr_eq(v, &var))
                    }
                    _ => false,
                })
            });
            if bad {
                continue;
            }
            let copy_var = mkvar(&var_name(&var), "local");
            copy_info_orig(&var, &copy_var);
            webvars_add(f, &copy_var);
            for fn_ in &functions {
                let fbody = match &*fn_.k() {
                    Kind::Function(fun) => fun.body.clone(),
                    _ => continue,
                };
                for node in ast::walk_block(&fbody) {
                    if let Kind::Name {
                        var: Some(nv),
                        name,
                    } = &mut *node.km()
                    {
                        if Rc::ptr_eq(nv, &var) {
                            *nv = copy_var.clone();
                            *name = var_name(&copy_var).into();
                        }
                    }
                }
            }
            let assign = ast::Assign(
                vec![ast::Name(&var_name(&copy_var), Some(copy_var.clone()))],
                vec![ast::Name(&var_name(&var), Some(var.clone()))],
            );
            match &mut *loop_node.km() {
                Kind::While { body, .. } => {
                    let at = index.min(body.len());
                    body.insert(at, assign);
                }
                Kind::Repeat { body, .. } => {
                    let at = index.min(body.len());
                    body.insert(at, assign);
                }
                Kind::NumFor(st) => {
                    let at = index.min(st.body.len());
                    st.body.insert(at, assign);
                }
                Kind::GenFor(st) => {
                    let at = index.min(st.body.len());
                    st.body.insert(at, assign);
                }
                _ => {}
            }
        }
    }
}

// Powered by LeakD

pub fn own_nodes(stats: &[Node]) -> Vec<Node> {
    let mut out = Vec::new();
    let mut stack: Vec<Node> = stats.to_vec();
    while let Some(n) = stack.pop() {
        out.push(n.clone());
        if !matches!(&*n.k(), Kind::Function(_)) {
            stack.extend(n.k().children());
        }
    }
    out
}

fn br_len(br: &BlockRef, root: &[Node]) -> usize {
    if br.owner.is_none() {
        root.len()
    } else {
        br.len()
    }
}

fn br_get(br: &BlockRef, root: &[Node], i: usize) -> Option<Node> {
    if br.owner.is_none() {
        root.get(i).cloned()
    } else {
        br.get(i)
    }
}

fn br_insert(br: &BlockRef, root: &mut Vec<Node>, idx: usize, node: Node) {
    if br.owner.is_none() {
        let at = idx.min(root.len());
        root.insert(at, node);
        return;
    }
    let owner = br.owner.as_ref().unwrap();
    let mut k = owner.km();
    match &mut *k {
        Kind::If(st) => match br.slot {
            Slot::IfBlock(i) => {
                if let Some(b) = st.blocks.get_mut(i) {
                    let at = idx.min(b.len());
                    b.insert(at, node);
                }
            }
            Slot::IfElse => {
                if let Some(b) = &mut st.orelse {
                    let at = idx.min(b.len());
                    b.insert(at, node);
                }
            }
            _ => {}
        },
        Kind::While { body, .. } => {
            let at = idx.min(body.len());
            body.insert(at, node);
        }
        Kind::Repeat { body, .. } => {
            let at = idx.min(body.len());
            body.insert(at, node);
        }
        Kind::NumFor(st) => {
            let at = idx.min(st.body.len());
            st.body.insert(at, node);
        }
        Kind::GenFor(st) => {
            let at = idx.min(st.body.len());
            st.body.insert(at, node);
        }
        Kind::Do { body } => {
            let at = idx.min(body.len());
            body.insert(at, node);
        }
        _ => {}
    }
}

fn br_replace(br: &BlockRef, root: &mut Vec<Node>, idx: usize, node: Node) {
    if br.owner.is_none() {
        if idx < root.len() {
            root[idx] = node;
        }
        return;
    }
    let owner = br.owner.as_ref().unwrap();
    let mut k = owner.km();
    match &mut *k {
        Kind::If(st) => match br.slot {
            Slot::IfBlock(i) => {
                if let Some(b) = st.blocks.get_mut(i) {
                    if idx < b.len() {
                        b[idx] = node;
                    }
                }
            }
            Slot::IfElse => {
                if let Some(b) = &mut st.orelse {
                    if idx < b.len() {
                        b[idx] = node;
                    }
                }
            }
            _ => {}
        },
        Kind::While { body, .. } => {
            if idx < body.len() {
                body[idx] = node;
            }
        }
        Kind::Repeat { body, .. } => {
            if idx < body.len() {
                body[idx] = node;
            }
        }
        Kind::NumFor(st) => {
            if idx < st.body.len() {
                st.body[idx] = node;
            }
        }
        Kind::GenFor(st) => {
            if idx < st.body.len() {
                st.body[idx] = node;
            }
        }
        Kind::Do { body } => {
            if idx < body.len() {
                body[idx] = node;
            }
        }
        _ => {}
    }
}

fn local_with_vars(names: Vec<String>, exprs: Vec<Node>, vars: Vec<Var>) -> Node {
    let n = ast::Local(names, exprs, None);
    if let Kind::Local(l) = &mut *n.km() {
        l.vars = Some(vars);
    }
    n
}

fn local_function_with_vars(name: &str, func: Node, vars: Vec<Var>) -> Node {
    let n = ast::LocalFunction(name, func);
    if let Kind::LocalFunction(lf) = &mut *n.km() {
        lf.vars = Some(vars);
    }
    n
}

fn names_of(vs: &[Var]) -> Vec<String> {
    vs.iter().map(|v| var_name(v)).collect()
}

pub fn declare_locals(
    f: &FuncRef,
    body: &mut Vec<Node>,
    carried_by_stmt: &HashMap<u64, HashSet<u64>>,
) {
    let mut owned_vars: Vec<Var> = f.borrow().webvars.clone();
    let params: Vec<Var> = f.borrow().params.clone();
    let param_ids: HashSet<u64> = params.iter().map(var_id).collect();
    owned_vars.retain(|v| !param_ids.contains(&var_id(v)));
    let mut seen: HashSet<u64> = HashSet::new();
    owned_vars.retain(|v| seen.insert(var_id(v)));
    let mut loopvars: HashSet<u64> = HashSet::new();
    for n in ast::walk_block(body) {
        if let Some(vars) = loop_vars(&n) {
            for v in vars {
                loopvars.insert(var_id(&v));
            }
        }
    }
    owned_vars.retain(|v| !loopvars.contains(&var_id(v)));
    let owned: HashSet<u64> = owned_vars.iter().map(var_id).collect();
    let mut refs = RefTable::new();
    collect_refs(body, &owned, &mut refs);

    struct Group {
        key: naming::ListKey,
        blk: BlockRef,
        items: Vec<(usize, Var)>,
    }
    let mut groups: Vec<Group> = Vec::new();
    for (v, rs) in &refs.entries {
        let (mut blk, mut first, level) = match common_block(rs) {
            Some(x) => x,
            None => continue,
        };
        let path0 = &rs[0].path;
        let mut lvl = level;
        while lvl >= 1 {
            let parent = path0[lvl - 1].stmt.clone();
            let mut hoisted = false;
            if let Some(p) = parent {
                let is_loop = is_loop_kind(&p.k());
                let carried = carried_by_stmt
                    .get(&p.id)
                    .map(|s| s.contains(&var_id(v)))
                    .unwrap_or(false);
                if is_loop && carried {
                    lvl -= 1;
                    blk = path0[lvl].block.clone();
                    first = path0[lvl].index;
                    hoisted = true;
                }
            }
            if !hoisted {
                break;
            }
        }
        if lvl != level {
            let key = blk.key();
            let mut best: Option<usize> = None;
            for r in rs {
                if r.path.len() > lvl && r.path[lvl].key == key {
                    let idx = r.path[lvl].index;
                    best = Some(best.map_or(idx, |b| b.min(idx)));
                }
            }
            if let Some(b) = best {
                first = b;
            }
        }
        let key = blk.key();
        if let Some(pos) = groups.iter().position(|g| g.key == key) {
            groups[pos].items.push((first, v.clone()));
        } else {
            groups.push(Group {
                key,
                blk,
                items: vec![(first, v.clone())],
            });
        }
    }

    for g in groups {
        let mut byidx: Vec<(usize, Vec<Var>)> = Vec::new();
        for (idx, v) in g.items {
            if let Some(pos) = byidx.iter().position(|x| x.0 == idx) {
                byidx[pos].1.push(v);
            } else {
                byidx.push((idx, vec![v]));
            }
        }
        let mut idxs: Vec<usize> = byidx.iter().map(|x| x.0).collect();
        idxs.sort();
        idxs.reverse();
        for idx in idxs {
            let vs = byidx.iter().find(|x| x.0 == idx).unwrap().1.clone();
            if idx >= br_len(&g.blk, body) {
                br_insert(
                    &g.blk,
                    body,
                    idx,
                    local_with_vars(names_of(&vs), Vec::new(), vs),
                );
                continue;
            }
            let st = match br_get(&g.blk, body, idx) {
                Some(s) => s,
                None => continue,
            };
            let mut replacement: Option<Node> = None;
            let mut inserted = false;
            {
                let k = st.k();
                if let Kind::Assign { targets, exprs } = &*k {
                    let mut tvars: Option<Vec<Var>> = Some(Vec::new());
                    for tg in targets.iter() {
                        if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                            tvars.as_mut().unwrap().push(v.clone());
                        } else {
                            tvars = None;
                            break;
                        }
                    }
                    if let Some(tvars) = tvars {
                        let tids: Vec<u64> = tvars.iter().map(var_id).collect();
                        let tset: HashSet<u64> = tids.iter().copied().collect();
                        let vset: HashSet<u64> = vs.iter().map(var_id).collect();
                        let no_ref_in_expr = !exprs.iter().any(|e| {
                            ast::walk(e).iter().any(|n| {
                                matches!(&*n.k(), Kind::Name { var: Some(v), .. } if vset.contains(&var_id(v)))
                            })
                        });
                        if tset == vset && tids.len() == tset.len() && no_ref_in_expr {
                            if exprs.len() == 1
                                && matches!(&*exprs[0].k(), Kind::Function(_))
                                && tvars.len() == 1
                            {
                                replacement = Some(local_function_with_vars(
                                    &var_name(&tvars[0]),
                                    exprs[0].clone(),
                                    vec![tvars[0].clone()],
                                ));
                            } else {
                                let mut es = (**exprs).clone();
                                if es.len() == tvars.len()
                                    && es.iter().all(|x| matches!(&*x.k(), Kind::Nil))
                                {
                                    es.clear();
                                }
                                replacement =
                                    Some(local_with_vars(names_of(&tvars), es, tvars.clone()));
                            }
                            inserted = true;
                        } else if tvars.len() == 1
                            && vs.len() == 1
                            && vset.contains(&var_id(&tvars[0]))
                            && exprs.len() == 1
                            && matches!(&*exprs[0].k(), Kind::Function(_))
                        {
                            replacement = Some(local_function_with_vars(
                                &var_name(&tvars[0]),
                                exprs[0].clone(),
                                vec![tvars[0].clone()],
                            ));
                            inserted = true;
                        }
                    }
                }
            }
            if inserted {
                if let Some(newst) = replacement {
                    br_replace(&g.blk, body, idx, newst);
                }
            } else {
                br_insert(
                    &g.blk,
                    body,
                    idx,
                    local_with_vars(names_of(&vs), Vec::new(), vs),
                );
            }
        }
    }
}

fn packcall(e: Node) -> Node {
    ast::Call(
        ast::Index(ast::Name("table", None), ast::String("pack")),
        vec![e],
    )
}

fn is_empty_multi(e: &Node) -> bool {
    match &*e.k() {
        Kind::Call { func, args } => {
            let is_unpack = match &*func.k() {
                Kind::Name { name, .. } => &**name == "unpack",
                _ => false,
            };
            is_unpack && args.len() == 1 && matches!(&*args[0].k(), Kind::Table(f) if f.is_empty())
        }
        _ => false,
    }
}

fn rexpr(e: &Node) -> Option<Node> {
    match &*e.k() {
        Kind::MultiRef { var } => {
            let name = var_name(var);
            let n1 = ast::Name(&name, Some(var.clone()));
            let n2 = ast::Name(&name, Some(var.clone()));
            Some(ast::Call(
                ast::Index(ast::Name("table", None), ast::String("unpack")),
                vec![
                    n1,
                    ast::Number(Num::Int(Int128::from_i128(1))),
                    ast::Index(n2, ast::String("n")),
                ],
            ))
        }
        Kind::SelectN { var, index } => {
            let name = var_name(var);
            Some(ast::Index(
                ast::Name(&name, Some(var.clone())),
                ast::Number(Num::Int(Int128::from_i128(*index as i128))),
            ))
        }
        _ => None,
    }
}

fn lower_stats(f: &FuncRef, stats: Vec<Node>) -> Vec<Node> {
    let mut out = Vec::new();
    for s in stats {
        if let Kind::Return { exprs } = &*s.k() {
            if exprs.len() == 1 && is_empty_multi(&exprs[0]) {
                out.push(ast::Return(Vec::new()));
                continue;
            }
        }
        if let Kind::MultiAssign { var, expr } = &*s.k() {
            let v = var.clone();
            let expr = expr.clone();
            webvars_add(f, &v);
            if v.borrow().info.is_none() {
                v.borrow_mut().info = Some(Box::new(crate::ir::var::VarInfo {
                    func: Some(f.clone()),
                    captured: false,
                    orig: Some(v.clone()),
                    discard: false,
                }));
            }
            let e = ast::rewrite_expr(&expr, &mut |x: &Node| rexpr(x));
            out.push(ast::Assign(
                vec![ast::Name(&var_name(&v), Some(v.clone()))],
                vec![packcall(e)],
            ));
            continue;
        }
        if let Kind::SetListMulti { table, index, expr } = &*s.k() {
            let table = table.clone();
            let index = index.clone();
            let expr = expr.clone();
            let p = mkvar("packed", "local");
            p.borrow_mut().info = Some(Box::new(crate::ir::var::VarInfo {
                func: Some(f.clone()),
                captured: false,
                orig: Some(p.clone()),
                discard: false,
            }));
            webvars_add(f, &p);
            let e = ast::rewrite_expr(&expr, &mut |x: &Node| rexpr(x));
            out.push(ast::Assign(
                vec![ast::Name(&var_name(&p), Some(p.clone()))],
                vec![packcall(e)],
            ));
            let iname = var_name(&p);
            let move_call = ast::Call(
                ast::Index(ast::Name("table", None), ast::String("move")),
                vec![
                    ast::Name(&iname, Some(p.clone())),
                    ast::Number(Num::Int(Int128::from_i128(1))),
                    ast::Index(ast::Name(&iname, Some(p.clone())), ast::String("n")),
                    ast::rewrite_expr(&index, &mut |x: &Node| rexpr(x)),
                    ast::rewrite_expr(&table, &mut |x: &Node| rexpr(x)),
                ],
            );
            out.push(ast::CallStat(move_call));
            continue;
        }
        ast::rewrite_stat(&s, &mut |x: &Node| rexpr(x));
        lower_blocks(f, &s);
        out.push(s);
    }
    out
}

// LeakD deobfuscator - leakd.fr

fn lower_blocks(f: &FuncRef, s: &Node) {
    enum Act {
        None,
        If(Vec<Vec<Node>>, Option<Vec<Node>>),
        Body(Slot, Vec<Node>),
    }
    let act = {
        let k = s.k();
        match &*k {
            Kind::If(st) => {
                let blocks = st.blocks.clone();
                let orelse = st.orelse.clone();
                let new_blocks: Vec<Vec<Node>> =
                    blocks.into_iter().map(|b| lower_stats(f, b)).collect();
                let new_else = orelse.map(|o| lower_stats(f, o));
                Act::If(new_blocks, new_else)
            }
            Kind::While { body, .. } => {
                Act::Body(Slot::WhileBody, lower_stats(f, body.as_ref().clone()))
            }
            Kind::Repeat { body, .. } => {
                Act::Body(Slot::RepeatBody, lower_stats(f, body.as_ref().clone()))
            }
            Kind::NumFor(st) => Act::Body(Slot::NumForBody, lower_stats(f, st.body.clone())),
            Kind::GenFor(st) => Act::Body(Slot::GenForBody, lower_stats(f, st.body.clone())),
            Kind::Do { body } => Act::Body(Slot::DoBody, lower_stats(f, body.clone())),
            _ => Act::None,
        }
    };
    match act {
        Act::None => {}
        Act::If(blocks, orelse) => {
            if let Kind::If(st) = &mut *s.km() {
                st.blocks = blocks;
                st.orelse = orelse;
            }
        }
        Act::Body(slot, nb) => match slot {
            Slot::WhileBody => {
                if let Kind::While { body, .. } = &mut *s.km() {
                    *body = Box::new(nb);
                }
            }
            Slot::RepeatBody => {
                if let Kind::Repeat { body, .. } = &mut *s.km() {
                    *body = Box::new(nb);
                }
            }
            Slot::NumForBody => {
                if let Kind::NumFor(st) = &mut *s.km() {
                    st.body = nb;
                }
            }
            Slot::GenForBody => {
                if let Kind::GenFor(st) = &mut *s.km() {
                    st.body = nb;
                }
            }
            Slot::DoBody => {
                if let Kind::Do { body } = &mut *s.km() {
                    *body = nb;
                }
            }
            _ => {}
        },
    }
}

pub fn lower_residues(f: &FuncRef, body: &mut Vec<Node>) {
    let old = std::mem::take(body);
    *body = lower_stats(f, old);
}

pub fn relink_declarations(f: &FuncRef, body: &[Node]) {
    let mut declared: HashSet<u64> = HashSet::new();

    fn fresh(v: &Var, f: &FuncRef, declared: &mut HashSet<u64>) -> Var {
        let id = var_id(v);
        if declared.insert(id) {
            return v.clone();
        }
        let w = mkvar(&var_name(v), "local");
        copy_info_orig(v, &w);
        webvars_add(f, &w);
        declared.insert(var_id(&w));
        w
    }

    #[derive(Clone, Copy)]
    enum Field {
        Vars,
        Pvars,
    }

    fn get_field(node: &Node, field: Field) -> Option<Vec<Var>> {
        let k = node.k();
        match field {
            Field::Vars => match &*k {
                Kind::Local(l) => l.vars.clone(),
                Kind::LocalFunction(s) => s.vars.clone(),
                Kind::NumFor(s) => s.vars.clone(),
                Kind::GenFor(s) => s.vars.clone(),
                _ => None,
            },
            Field::Pvars => match &*k {
                Kind::Function(f) => f.pvars.clone(),
                _ => None,
            },
        }
    }

    fn set_field(node: &Node, field: Field, new: Vec<Var>) {
        match field {
            Field::Vars => match &mut *node.km() {
                Kind::Local(l) => l.vars = Some(new),
                Kind::LocalFunction(s) => s.vars = Some(new),
                Kind::NumFor(s) => s.vars = Some(new),
                Kind::GenFor(s) => s.vars = Some(new),
                _ => {}
            },
            Field::Pvars => {
                if let Kind::Function(f) = &mut *node.km() {
                    f.pvars = Some(new);
                }
            }
        }
    }

    fn bind(
        env: &HashMap<u64, Var>,
        node: &Node,
        field: Field,
        f: &FuncRef,
        declared: &mut HashSet<u64>,
    ) -> HashMap<u64, Var> {
        let vs = match get_field(node, field) {
            Some(v) if !v.is_empty() => v,
            _ => return env.clone(),
        };
        let mut env = env.clone();
        let mut new = Vec::new();
        for v in vs {
            let w = fresh(&v, f, declared);
            if !Rc::ptr_eq(&w, &v) {
                env.insert(var_id(&v), w.clone());
            } else if env.contains_key(&var_id(&v)) {
                env.remove(&var_id(&v));
            }
            new.push(w);
        }
        set_field(node, field, new);
        env
    }

    fn expr(e: &Node, env: &HashMap<u64, Var>, f: &FuncRef, declared: &mut HashSet<u64>) {
        let mut stack = vec![e.clone()];
        while let Some(n) = stack.pop() {
            let kind = n.k();
            match &*kind {
                Kind::Name { var: Some(v), .. } => {
                    if let Some(w) = env.get(&var_id(v)) {
                        let w = w.clone();
                        drop(kind);
                        if let Kind::Name { var, .. } = &mut *n.km() {
                            *var = Some(w);
                        }
                    }
                }
                Kind::Function(fun) => {
                    let fbody = fun.body.clone();
                    drop(kind);
                    let env2 = bind(env, &n, Field::Pvars, f, declared);
                    block(&fbody, &env2, f, declared);
                }
                _ => {
                    stack.extend(kind.children());
                }
            }
        }
    }

    fn block(
        stats: &[Node],
        env: &HashMap<u64, Var>,
        f: &FuncRef,
        declared: &mut HashSet<u64>,
    ) -> HashMap<u64, Var> {
        let mut env = env.clone();
        for s in stats {
            let kind = s.k();
            match &*kind {
                Kind::Local(l) => {
                    let exprs = l.exprs.clone();
                    drop(kind);
                    for e in &exprs {
                        expr(e, &env, f, declared);
                    }
                    env = bind(&env, s, Field::Vars, f, declared);
                }
                Kind::LocalFunction(lf) => {
                    let func = lf.func.clone();
                    drop(kind);
                    env = bind(&env, s, Field::Vars, f, declared);
                    expr(&func, &env, f, declared);
                }
                Kind::NumFor(st) => {
                    let mut exprs = vec![st.start.clone(), st.stop.clone()];
                    if let Some(x) = &st.step {
                        exprs.push(x.clone());
                    }
                    let b = st.body.clone();
                    drop(kind);
                    for e in &exprs {
                        expr(e, &env, f, declared);
                    }
                    let env2 = bind(&env, s, Field::Vars, f, declared);
                    block(&b, &env2, f, declared);
                }
                Kind::GenFor(st) => {
                    let exprs = st.exprs.clone();
                    let b = st.body.clone();
                    drop(kind);
                    for e in &exprs {
                        expr(e, &env, f, declared);
                    }
                    let env2 = bind(&env, s, Field::Vars, f, declared);
                    block(&b, &env2, f, declared);
                }
                Kind::If(st) => {
                    let tests = st.tests.clone();
                    let blocks = st.blocks.clone();
                    let orelse = st.orelse.clone();
                    drop(kind);
                    for c in &tests {
                        expr(c, &env, f, declared);
                    }
                    for b in &blocks {
                        block(b, &env, f, declared);
                    }
                    if let Some(o) = &orelse {
                        block(o, &env, f, declared);
                    }
                }
                Kind::While { cond, body } => {
                    let cond = cond.clone();
                    let b = body.clone();
                    drop(kind);
                    expr(&cond, &env, f, declared);
                    block(&b, &env, f, declared);
                }
                Kind::Repeat { body, cond } => {
                    let b = body.clone();
                    let cond = cond.clone();
                    drop(kind);
                    let inner = block(&b, &env, f, declared);
                    expr(&cond, &inner, f, declared);
                }
                Kind::Do { body } => {
                    let b = body.clone();
                    drop(kind);
                    block(&b, &env, f, declared);
                }
                _ => {
                    let mut children = Vec::new();
                    for c in kind.children() {
                        if is_expr_kind(&c.k()) {
                            children.push(c);
                        }
                    }
                    drop(kind);
                    for c in &children {
                        expr(c, &env, f, declared);
                    }
                }
            }
        }
        env
    }

    block(body, &HashMap::new(), f, &mut declared);

    for n in ast::walk_block(body) {
        let name = {
            let k = n.k();
            match &*k {
                Kind::Name { var: Some(v), .. } => Some(var_name(v)),
                _ => None,
            }
        };
        if let Some(name) = name {
            if let Kind::Name { name: slot, .. } = &mut *n.km() {
                *slot = name.into();
            }
        }
    }
}

pub const ROBLOX_SERVICES: &[&str] = &[
    "AdService",
    "AnalyticsService",
    "AssetService",
    "AvatarEditorService",
    "BadgeService",
    "ChangeHistoryService",
    "Chat",
    "CollectionService",
    "ContentProvider",
    "ContextActionService",
    "CoreGui",
    "DataStoreService",
    "Debris",
    "DraggerService",
    "GamePassService",
    "Geometry",
    "GroupService",
    "GuiService",
    "HapticService",
    "HttpService",
    "InsertService",
    "JointsService",
    "KeyframeSequenceProvider",
    "Lighting",
    "LocalizationService",
    "LogService",
    "MarketplaceService",
    "MaterialService",
    "MemStorageService",
    "MessagingService",
    "MeshContentProvider",
    "MouseService",
    "NetworkClient",
    "NetworkServer",
    "NetworkSettings",
    "NotificationService",
    "PathfindingService",
    "PhysicsService",
    "PlayerEmulatorService",
    "Players",
    "PluginDebugService",
    "PluginGuiService",
    "PluginManagementService",
    "PluginPolicyService",
    "PolicyService",
    "ProximityPromptService",
    "PublishService",
    "RbxAnalyticsService",
    "RenderSettings",
    "ReplicatedFirst",
    "ReplicatedStorage",
    "RobloxPluginGuiService",
    "RobloxReplicatedStorage",
    "RobloxServerStorage",
    "RunService",
    "ScriptContext",
    "Selection",
    "ServerScriptService",
    "ServerStorage",
    "SessionService",
    "SocialService",
    "SoundService",
    "SpawnerService",
    "SpeechService",
    "StarterGui",
    "StarterPack",
    "StarterPlayer",
    "Stats",
    "Studio",
    "StudioService",
    "Teams",
    "TeleportService",
    "TestService",
    "TextChatService",
    "TextService",
    "ThirdPartyUserService",
    "TimerService",
    "TouchInputService",
    "TracerService",
    "TweenService",
    "UserGameSettings",
    "UserInputService",
    "UserService",
    "VRService",
    "VersionControlService",
    "VirtualInputManager",
    "VirtualUser",
    "Visit",
    "Workspace",
];

fn probe_rew(e: &Node) -> Option<Node> {
    if let Kind::Method(d) = &*e.k() {
        let MethodData { obj, name, args } = &**d;
        if name == "GetService" {
            if let Some(a) = args.first() {
                if let Kind::Str(s) = &*a.k() {
                    if !ROBLOX_SERVICES.contains(&s.as_ref()) {
                        let obj = obj.clone();
                        let mut call_args =
                            vec![ast::Index(obj.clone(), ast::String("GetService")), obj];
                        call_args.extend(args.iter().cloned());
                        return Some(ast::Call(ast::Name("pcall", None), call_args));
                    }
                }
            }
        }
    }
    if let Kind::Call { func, args } = &*e.k() {
        if let Kind::Index { key, .. } = &*func.k() {
            if let Kind::Str(kv) = &*key.k() {
                if (kv.as_ref() == "GetService" || kv.as_ref() == "getService") && args.len() >= 2 {
                    if let Kind::Str(sv) = &*args[1].k() {
                        if !ROBLOX_SERVICES.contains(&sv.as_ref()) {
                            let mut call_args = vec![func.clone()];
                            call_args.extend(args.iter().cloned());
                            return Some(ast::Call(ast::Name("pcall", None), call_args));
                        }
                    }
                }
            }
        }
    }
    None
}

fn probe_conds(s: &Node) {
    enum C {
        Tests(Vec<Node>),
        Cond(Node),
    }
    let change = {
        let k = s.k();
        match &*k {
            Kind::If(st) => Some(C::Tests(
                st.tests
                    .iter()
                    .map(|c| ast::rewrite_expr(c, &mut |e: &Node| probe_rew(e)))
                    .collect(),
            )),
            Kind::While { cond, .. } | Kind::Repeat { cond, .. } => {
                Some(C::Cond(ast::rewrite_expr(cond, &mut |e: &Node| {
                    probe_rew(e)
                })))
            }
            _ => None,
        }
    };
    match change {
        Some(C::Tests(t)) => {
            if let Kind::If(st) = &mut *s.km() {
                st.tests = t;
            }
        }
        Some(C::Cond(c)) => match &mut *s.km() {
            Kind::While { cond, .. } | Kind::Repeat { cond, .. } => {
                *cond = c;
            }
            _ => {}
        },
        None => {}
    }
}

fn visit_probes(n: &Node) {
    if matches!(
        &*n.k(),
        Kind::If(_) | Kind::While { .. } | Kind::Repeat { .. }
    ) {
        probe_conds(n);
    }
    for c in n.k().children() {
        visit_probes(&c);
    }
}

pub fn neutralize_probes(body: &[Node]) {
    for s in body {
        visit_probes(s);
    }
}

#[derive(Clone, Default)]
pub struct LoopMaps {
    pub header_of: HashMap<u64, u64>,
    pub follow_of: HashMap<u64, Option<u64>>,
}

thread_local! {
    static LOOP_MAPS: RefCell<HashMap<usize, LoopMaps>> = RefCell::new(HashMap::new());
}

pub fn clear_loop_maps() {
    LOOP_MAPS.with(|m| m.borrow_mut().clear());
}

fn func_ptr(f: &FuncRef) -> usize {
    Rc::as_ptr(f) as usize
}

fn local_loop_maps(f: &FuncRef) -> Option<LoopMaps> {
    LOOP_MAPS.with(|m| m.borrow().get(&func_ptr(f)).cloned())
}

pub fn loop_maps(f: &FuncRef) -> LoopMaps {
    if let Some(m) = local_loop_maps(f) {
        return m;
    }
    LoopMaps {
        header_of: crate::decompile::structure::loop_header_of(f),
        follow_of: crate::decompile::structure::loop_follow_of(f),
    }
}

fn header_map(f: &FuncRef) -> HashMap<u64, u64> {
    loop_maps(f).header_of
}

fn follow_map(f: &FuncRef) -> HashMap<u64, Option<u64>> {
    loop_maps(f).follow_of
}

pub fn carried_by_stmt(
    f: &FuncRef,
    live_in: &HashMap<u64, HashSet<u64>>,
) -> HashMap<u64, HashSet<u64>> {
    let mut carried = HashMap::new();
    for (sid, hid) in header_map(f) {
        carried.insert(sid, live_in.get(&hid).cloned().unwrap_or_default());
    }
    carried
}

// LeakD | leakd.fr
