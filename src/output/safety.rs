// LeakD - made by prostone

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::decompile::decomp_util::stat_defs;
use crate::decompile::structure::{StructError, Structurer};
use crate::ir::var::{var_id, FuncRef, Var};
use crate::syntax::ast::{walk, walk_block, Key, Kind, Node};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScopeError(pub String);

impl std::fmt::Display for ScopeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ScopeError {}

impl From<ScopeError> for crate::common::error::MvError {
    fn from(e: ScopeError) -> crate::common::error::MvError {
        crate::common::error::MvError::ScopeErr(e.0)
    }
}

pub type ScopeResult<T> = Result<T, ScopeError>;

fn expr_scope(e: &Node, vis: &HashSet<u64>) -> ScopeResult<()> {
    let mut stack = vec![e.clone()];
    while let Some(n) = stack.pop() {
        let k = n.k();
        match &*k {
            Kind::Function(f) => {
                let mut inner = vis.clone();
                if let Some(pv) = &f.pvars {
                    inner.extend(pv.iter().map(var_id));
                }
                block_scope(&f.body, &inner)?;
                continue;
            }
            Kind::Name { name, var: Some(v) } => {
                if !vis.contains(&var_id(v)) {
                    return Err(ScopeError(format!("local {} used outside its scope", name)));
                }
            }
            _ => {}
        }
        stack.extend(k.children());
    }
    Ok(())
}

fn block_scope(stats: &[Node], visible: &HashSet<u64>) -> ScopeResult<HashSet<u64>> {
    let mut vis = visible.clone();
    for s in stats {
        let k = s.k();
        match &*k {
            Kind::Local(l) => {
                for e in &l.exprs {
                    expr_scope(e, &vis)?;
                }
                if let Some(vs) = &l.vars {
                    vis.extend(vs.iter().map(var_id));
                }
            }
            Kind::LocalFunction(lf) => {
                if let Some(vs) = &lf.vars {
                    vis.extend(vs.iter().map(var_id));
                }
                expr_scope(&lf.func, &vis)?;
            }
            Kind::NumFor(nf) => {
                expr_scope(&nf.start, &vis)?;
                expr_scope(&nf.stop, &vis)?;
                if let Some(step) = &nf.step {
                    expr_scope(step, &vis)?;
                }
                let mut inner = vis.clone();
                if let Some(vs) = &nf.vars {
                    inner.extend(vs.iter().map(var_id));
                }
                block_scope(&nf.body, &inner)?;
            }
            Kind::GenFor(gf) => {
                for e in &gf.exprs {
                    expr_scope(e, &vis)?;
                }
                let mut inner = vis.clone();
                if let Some(vs) = &gf.vars {
                    inner.extend(vs.iter().map(var_id));
                }
                block_scope(&gf.body, &inner)?;
            }
            Kind::If(st) => {
                for c in &st.tests {
                    expr_scope(c, &vis)?;
                }
                for b in &st.blocks {
                    block_scope(b, &vis)?;
                }
                if let Some(o) = &st.orelse {
                    if !o.is_empty() {
                        block_scope(o, &vis)?;
                    }
                }
            }
            Kind::While { cond, body } => {
                expr_scope(cond, &vis)?;
                block_scope(body, &vis)?;
            }
            Kind::Repeat { body, cond } => {
                let inner = block_scope(body, &vis)?;
                expr_scope(cond, &inner)?;
            }
            Kind::Do { body } => {
                block_scope(body, &vis)?;
            }
            _ => {
                for c in k.children() {
                    expr_scope(&c, &vis)?;
                }
            }
        }
    }
    Ok(vis)
}

pub fn check_scopes(body: &[Node]) -> ScopeResult<()> {
    block_scope(body, &HashSet::new()).map(|_| ())
}

pub fn is_loop(st: &Node) -> bool {
    matches!(
        &*st.k(),
        Kind::While { .. } | Kind::Repeat { .. } | Kind::NumFor(_) | Kind::GenFor(_)
    )
}

fn loop_body(st: &Node) -> Vec<Node> {
    match &*st.k() {
        Kind::While { body, .. } => body.as_ref().clone(),
        Kind::Repeat { body, .. } => body.as_ref().clone(),
        Kind::NumFor(s) => s.body.clone(),
        Kind::GenFor(s) => s.body.clone(),
        _ => Vec::new(),
    }
}

pub fn own(stats: &[Node]) -> Vec<Node> {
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

fn walk_flat(n: &Node) -> Vec<Node> {
    walk(n)
}

#[derive(Clone, Debug)]
pub struct LoopDef {
    pub header: u64,
    pub body: HashSet<u64>,
}

impl LoopDef {
    pub fn new(header: u64, body: HashSet<u64>) -> LoopDef {
        LoopDef { header, body }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Closed {
    pub headers: HashSet<u64>,
    pub loops_of: HashMap<u64, HashSet<u64>>,
    pub snapshot_loops: HashMap<u64, HashSet<u64>>,
}

pub type ClosureCaptures = HashMap<Option<Key>, HashSet<u64>>;

fn stat_defines_var(n: &Node, var: &Var) -> bool {
    let vid = var_id(var);
    if stat_defs(n).iter().any(|v| var_id(v) == vid) {
        return true;
    }
    match &*n.k() {
        Kind::CompoundAssign { target, .. } | Kind::FunctionStat { target, .. } => {
            match &*target.k() {
                Kind::Name { var: Some(v), .. } => var_id(v) == vid,
                _ => false,
            }
        }
        _ => false,
    }
}

fn references_var(s: &Node, var: &Var, captures: &ClosureCaptures) -> bool {
    let vid = var_id(var);
    for n in walk_flat(s) {
        if let Kind::ClosureExpr(c) = &*n.k() {
            if let Some(set) = captures.get(&c.proto) {
                if set.contains(&vid) {
                    return true;
                }
            }
        }
    }
    false
}

impl Closed {
    pub fn from_loops(
        loops: &[LoopDef],
        blocks: &[(u64, Vec<Node>)],
        captures: &ClosureCaptures,
    ) -> Closed {
        let headers: HashSet<u64> = loops.iter().map(|l| l.header).collect();
        let mut loops_of: HashMap<u64, HashSet<u64>> = HashMap::new();
        for (bid, stats) in blocks {
            let closes: Vec<u64> = stats
                .iter()
                .filter_map(|x| match &*x.k() {
                    Kind::Close { var } => match &*var.k() {
                        Kind::Name { var: Some(v), .. } => Some(var_id(v)),
                        _ => None,
                    },
                    _ => None,
                })
                .collect();
            if closes.is_empty() {
                continue;
            }
            let hs: HashSet<u64> = loops
                .iter()
                .filter(|l| l.body.contains(bid))
                .map(|l| l.header)
                .collect();
            for v in closes {
                if !hs.is_empty() {
                    loops_of.entry(v).or_default().extend(hs.iter().copied());
                }
            }
        }
        let mut snapshot_loops: HashMap<u64, HashSet<u64>> = HashMap::new();
        for ld in loops {
            let single = ld.body.len() == 1 && ld.body.contains(&ld.header);
            for (bid, stats) in blocks.iter().filter(|(id, _)| ld.body.contains(id)) {
                for i in 1..stats.len() {
                    let var = match &*stats[i].k() {
                        Kind::Close { var } => match &*var.k() {
                            Kind::Name { var: Some(v), .. } => v.clone(),
                            _ => continue,
                        },
                        _ => continue,
                    };
                    let prev = match stats[..i]
                        .iter()
                        .rev()
                        .find(|s| !matches!(&*s.k(), Kind::Close { .. }))
                    {
                        Some(p) => p,
                        None => continue,
                    };
                    if !matches!(&*prev.k(), Kind::CallStat { .. })
                        || own(&stats[..i]).iter().any(|n| stat_defines_var(n, &var))
                        || !references_var(prev, &var, captures)
                    {
                        continue;
                    }
                    let redefined = || {
                        blocks
                            .iter()
                            .filter(|(id, _)| ld.body.contains(id))
                            .any(|(_, s)| own(s).iter().any(|n| stat_defines_var(n, &var)))
                    };
                    if !single && !redefined() {
                        continue;
                    }
                    let other = blocks.iter().any(|(oid, ostats)| {
                        ostats.iter().any(|s| {
                            !(oid == bid && Rc::ptr_eq(s, prev))
                                && references_var(s, &var, captures)
                        })
                    });
                    if !other {
                        snapshot_loops
                            .entry(ld.header)
                            .or_default()
                            .insert(var_id(&var));
                    }
                }
            }
        }
        Closed {
            headers,
            loops_of,
            snapshot_loops,
        }
    }

    pub fn from_func(f: &FuncRef) -> Result<Closed, StructError> {
        let st = Structurer::from_func(f)?;
        let blocks: Vec<(u64, Vec<Node>)> = st
            .blocks
            .iter()
            .map(|b| {
                let bd = b.borrow();
                (bd.id, bd.stats.clone())
            })
            .collect();
        let loops: Vec<LoopDef> = st
            .loops
            .iter()
            .map(|(h, info)| LoopDef::new(*h, info.body.clone()))
            .collect();
        let captures = closure_captures_of(f);
        Ok(Closed::from_loops(&loops, &blocks, &captures))
    }

    pub fn is_truthy(&self) -> bool {
        !self.loops_of.is_empty()
    }

    pub fn in_loop(&self, header: Option<u64>) -> HashSet<u64> {
        match header {
            Some(h) if self.headers.contains(&h) => self
                .loops_of
                .iter()
                .filter(|(_, hs)| hs.contains(&h))
                .map(|(v, _)| *v)
                .collect(),
            _ => self.loops_of.keys().copied().collect(),
        }
    }
}

fn closure_captures_of(f: &FuncRef) -> ClosureCaptures {
    let fd = f.borrow();
    fd.closure_captures
        .iter()
        .map(|(k, vs)| {
            (
                Some(Key::Id(*k)),
                vs.iter().map(var_id).collect::<HashSet<u64>>(),
            )
        })
        .collect()
}

pub fn closed_in_loops(f: &FuncRef) -> Result<Closed, StructError> {
    Closed::from_func(f)
}

pub fn check_loop_captures(
    body: &[Node],
    closed: &Closed,
    loop_header_of: Option<&HashMap<u64, u64>>,
) -> ScopeResult<()> {
    if !closed.is_truthy() {
        return Ok(());
    }
    let empty: HashMap<u64, u64> = HashMap::new();
    let headers = loop_header_of.unwrap_or(&empty);
    for s in own(body) {
        if !is_loop(&s) {
            continue;
        }
        let mut declared: HashSet<u64> = match &*s.k() {
            Kind::NumFor(nf) => nf
                .vars
                .as_ref()
                .map(|v| v.iter().map(var_id).collect())
                .unwrap_or_default(),
            Kind::GenFor(gf) => gf
                .vars
                .as_ref()
                .map(|v| v.iter().map(var_id).collect())
                .unwrap_or_default(),
            _ => HashSet::new(),
        };
        let mut assigned: HashSet<u64> = HashSet::new();
        let mut closures: Vec<Node> = Vec::new();
        for n in own(&loop_body(&s)) {
            let k = n.k();
            match &*k {
                Kind::Local(l) => {
                    if let Some(vs) = &l.vars {
                        if !vs.is_empty() {
                            declared.extend(vs.iter().map(var_id));
                        }
                    }
                }
                Kind::LocalFunction(lf) => {
                    if let Some(vs) = &lf.vars {
                        if !vs.is_empty() {
                            declared.extend(vs.iter().map(var_id));
                        }
                    }
                }
                Kind::NumFor(nf) => {
                    if let Some(vs) = &nf.vars {
                        if !vs.is_empty() {
                            declared.extend(vs.iter().map(var_id));
                        }
                    }
                }
                Kind::GenFor(gf) => {
                    if let Some(vs) = &gf.vars {
                        if !vs.is_empty() {
                            declared.extend(vs.iter().map(var_id));
                        }
                    }
                }
                Kind::Assign { targets, .. } => {
                    for tg in targets.iter() {
                        if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                            assigned.insert(var_id(v));
                        }
                    }
                }
                Kind::Function(_) => closures.push(n.clone()),
                _ => {}
            }
        }
        let header = headers.get(&s.id).copied();
        let here = closed.in_loop(header);
        let shared: Vec<u64> = assigned
            .into_iter()
            .filter(|v| here.contains(v) && !declared.contains(v))
            .collect();
        if shared.is_empty() {
            continue;
        }
        let shared: HashSet<u64> = shared.into_iter().collect();
        for fn_node in &closures {
            let fbody = match &*fn_node.k() {
                Kind::Function(f) => f.body.clone(),
                _ => Vec::new(),
            };
            for m in walk_block(&fbody) {
                if let Kind::Name { name, var: Some(v) } = &*m.k() {
                    if shared.contains(&var_id(v)) {
                        return Err(ScopeError(format!(
                            "closures of different iterations would share {}",
                            name
                        )));
                    }
                }
            }
        }
    }
    Ok(())
}

// leakd.fr
