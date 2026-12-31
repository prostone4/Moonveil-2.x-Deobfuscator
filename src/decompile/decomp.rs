// leakd.fr - by prostone

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::decompile::decomp_util::{
    expr_vars, rewrite_block, rewrite_term, stat_exprs, term_exprs,
};
use crate::ir::cfg::{Block, BlockData, Term, CFG};
use crate::ir::var::{mkvar, same_var, v, var_id, var_name, FrameRef, FuncRef, Var, VarInfo};
use crate::syntax::ast::*;
use crate::vm::engine::Engine;

pub struct Func {
    pub frame: Option<FrameRef>,
    pub frame_id: Option<u64>,
    pub frame_vararg: bool,
    pub key: Option<u64>,
    pub cfg: Option<CFG>,
    pub params: Vec<Var>,
    pub is_vararg: bool,
    pub children: Vec<FuncRef>,
    pub parent: Option<FuncRef>,
    pub captured: HashSet<u64>,
    pub extern_vars: HashSet<u64>,
    pub body: Option<Vec<Node>>,
    pub name_hint: Option<String>,
    pub webvars: Vec<Var>,
    pub native: bool,
    pub entry_defs: Vec<Var>,
    pub closure_captures: Vec<(u64, Vec<Var>)>,
    pub closure_web: Vec<((u64, u64), Var)>,
}

impl Func {
    pub fn new() -> FuncRef {
        Rc::new(RefCell::new(Func {
            frame: None,
            frame_id: None,
            frame_vararg: false,
            key: None,
            cfg: None,
            params: Vec::new(),
            is_vararg: false,
            children: Vec::new(),
            parent: None,
            captured: HashSet::new(),
            extern_vars: HashSet::new(),
            body: None,
            name_hint: None,
            webvars: Vec::new(),
            native: false,
            entry_defs: Vec::new(),
            closure_captures: Vec::new(),
            closure_web: Vec::new(),
        }))
    }

    pub fn add_child(&mut self, c: FuncRef) {
        self.children.push(c);
    }

    pub fn captures_add(&mut self, key: u64, var: Var) {
        let vid = var_id(&var);
        if let Some((_, list)) = self.closure_captures.iter_mut().find(|(k, _)| *k == key) {
            if !list.iter().any(|w| var_id(w) == vid) {
                list.push(var);
            }
            return;
        }
        self.closure_captures.push((key, vec![var]));
    }

    pub fn captures_get(&self, key: u64) -> Option<&Vec<Var>> {
        self.closure_captures
            .iter()
            .find(|(k, _)| *k == key)
            .map(|(_, v)| v)
    }

    pub fn closure_web_get(&self, key: u64, reg: u64) -> Option<&Var> {
        self.closure_web
            .iter()
            .find(|((k, r), _)| *k == key && *r == reg)
            .map(|(_, w)| w)
    }
}

pub fn function_with_pvars(
    params: Vec<String>,
    is_vararg: bool,
    body: Vec<Node>,
    name: Option<String>,
    pvars: Vec<Var>,
) -> Node {
    let node = Function(params, is_vararg, body, name);
    if let Kind::Function(f) = &mut *node.km() {
        f.pvars = Some(pvars);
    }
    node
}

pub fn func_pvars(node: &Node) -> Vec<Var> {
    match &*node.k() {
        Kind::Function(f) => f.pvars.clone().unwrap_or_default(),
        _ => Vec::new(),
    }
}

fn func_frame_id(f: &FuncRef) -> Option<u64> {
    f.borrow().frame_id
}

pub fn all_args(k: i64) -> Node {
    Call(
        Name("__allargs", None),
        vec![Number(Num::Int(Int128::from_i128(k as i128)))],
    )
}

pub fn is_all_args(e: &Node) -> bool {
    if let Kind::Call { func, .. } = &*e.k() {
        if let Kind::Name { name, var } = &*func.k() {
            return &**name == "__allargs" && var.is_none();
        }
    }
    false
}

pub fn all_args_from(e: &Node) -> i64 {
    if let Kind::Call { args, .. } = &*e.k() {
        if let Some(a) = args.first() {
            if let Kind::Number(n) = &*a.k() {
                return num_i64(n).unwrap_or(0);
            }
        }
    }
    panic!("not an all-args placeholder")
}

pub fn num_i64(n: &NumLit) -> Option<i64> {
    match n.to_num() {
        Num::Int(i) => Some((i).to_i128() as i64),
        Num::Float(f) => {
            if f.fract() == 0.0 {
                Some(f as i64)
            } else {
                None
            }
        }
    }
}

fn num_eq(n: &NumLit, k: i64) -> bool {
    match n.to_num() {
        Num::Int(i) => i == k as i128,
        Num::Float(f) => f == k as f64,
    }
}

fn num_add_num(n: &NumLit, k: i64) -> Num {
    match n.to_num() {
        Num::Int(i) => Num::Int(i + k as i128),
        Num::Float(f) => Num::Float(f + k as f64),
    }
}

pub fn prepare(f: &FuncRef) {
    let (new_vm, args_var, n, fr_is_vararg, mut cfg) = {
        let mut fb = f.borrow_mut();
        let cfg = match fb.cfg.take() {
            Some(c) => c,
            None => return,
        };
        let frame = fb.frame.clone();
        let (new_vm, args_var, numparams) = match &frame {
            Some(fr) => {
                let d = fr.borrow();
                (d.new_vm, d.args_var.clone(), d.numparams)
            }
            None => (false, mkvar("ARGS", "args"), 0usize),
        };
        let fv = fb.frame_vararg;
        (new_vm, args_var, numparams, fv, cfg)
    };
    if new_vm {
        cfg.merge_equivalent_blocks();
    }
    cfg.simplify();
    let params: Vec<Var> = (1..=n)
        .map(|i| mkvar(&format!("arg{}", i), "param"))
        .collect();
    f.borrow_mut().params = params.clone();
    let mut vararg = false;

    let mut rw = |e: &Node| -> Option<Node> {
        let k = e.k();
        match &*k {
            Kind::SelectN { var, index } if same_var(var, &args_var) => {
                if *index >= 1 && *index <= n as i64 {
                    return Some(v(&params[*index as usize - 1]));
                }
                vararg = true;
                let kk = *index - n as i64;
                if kk == 1 {
                    return Some(Paren(Vararg()));
                }
                return Some(Paren(Call(
                    Name("select", None),
                    vec![Number(Num::Int(Int128::from_i128(kk as i128))), Vararg()],
                )));
            }
            Kind::Call { func, args } => {
                let is_select = matches!(&*func.k(), Kind::Name { name, var } if &**name == "select" && var.is_none());
                if is_select
                    && args.len() == 2
                    && is_all_args(&args[1])
                    && all_args_from(&args[1]) == 1
                {
                    let a0 = &args[0];
                    vararg = true;
                    if let Kind::Str(s) = &*a0.k() {
                        if s.as_ref() == "#" {
                            let r = Call(Name("select", None), vec![String("#"), Vararg()]);
                            return Some(if n > 0 {
                                BinOp("+", r, Number(Num::Int(Int128::from_i128(n as i128))))
                            } else {
                                r
                            });
                        }
                    }
                    if let Kind::Number(v0) = &*a0.k() {
                        if num_eq(v0, n as i64 + 1) {
                            return Some(Vararg());
                        }
                        if let Some(i) = num_i64(v0) {
                            if i > n as i64 + 1 {
                                return Some(Call(
                                    Name("select", None),
                                    vec![Number(num_add_num(v0, -(n as i64))), Vararg()],
                                ));
                            }
                            if i >= 1 && i <= n as i64 && num_eq(v0, i) {
                                return Some(all_args(i));
                            }
                        } else if let Some(x) = v0.as_float() {
                            if x > (n as i64 + 1) as f64 {
                                return Some(Call(
                                    Name("select", None),
                                    vec![Number(Num::Float(x - n as f64)), Vararg()],
                                ));
                            }
                        }
                    }
                }
                None
            }
            Kind::MultiRef { var } if same_var(var, &args_var) => {
                vararg = true;
                Some(all_args(1))
            }
            _ => None,
        }
    };

    let blocks = cfg.blocks();
    for b in &blocks {
        let stats = b.borrow().stats.clone();
        rewrite_block(&stats, &mut rw);
        let term = b.borrow().term.clone();
        if let Some(t) = term {
            b.borrow_mut().term = Some(rewrite_term(&t, &mut rw));
        }
    }
    drop(rw);

    let tail = |k: i64| -> Vec<Node> {
        let mut out: Vec<Node> = Vec::new();
        if k >= 1 && (k as usize) <= params.len() {
            out.extend(params[(k - 1) as usize..].iter().map(v));
        }
        out.push(Vararg());
        out
    };
    let expand_list = |lst: &[Node]| -> Vec<Node> {
        if let Some(last) = lst.last() {
            if is_all_args(last) {
                let mut out = lst[..lst.len() - 1].to_vec();
                out.extend(tail(all_args_from(last)));
                return out;
            }
        }
        lst.to_vec()
    };

    let mut rw2 = |e: &Node| -> Option<Node> {
        let mut new_args: Option<Vec<Node>> = None;
        let mut new_fields: Option<Vec<Field>> = None;
        {
            let k = e.k();
            match &*k {
                Kind::Call { args, .. } => {
                    new_args = Some(expand_list(args));
                }
                Kind::Method(d) => {
                    new_args = Some(expand_list(&d.args));
                }
                Kind::Table(fields) => {
                    if let Some(Field(FieldKind::Pos, _, last)) = fields.last() {
                        if is_all_args(last) {
                            let kk = all_args_from(last);
                            let mut nf = fields[..fields.len() - 1].to_vec();
                            for x in tail(kk) {
                                nf.push(Field(FieldKind::Pos, None, x));
                            }
                            new_fields = Some(nf);
                        }
                    }
                }
                _ => {}
            }
        }
        if let Some(a) = new_args {
            match &mut *e.km() {
                Kind::Call { args, .. } => *args = Box::new(a),
                Kind::Method(d) => d.args = a,
                _ => {}
            }
        }
        if let Some(f) = new_fields {
            if let Kind::Table(fields) = &mut *e.km() {
                *fields = f;
            }
        }
        None
    };

    let open_tail = |k: i64| -> Node {
        if k == n as i64 + 1 {
            Vararg()
        } else {
            Call(
                Name("select", None),
                vec![
                    Number(Num::Int(Int128::from_i128((k - n as i64) as i128))),
                    Vararg(),
                ],
            )
        }
    };

    #[derive(Clone)]
    enum Staged {
        None,
        Assign(Vec<Node>),
        SetList(i64, Node, Node),
    }

    for b in &blocks {
        let stats = b.borrow().stats.clone();
        let mut out: Vec<Node> = Vec::new();
        for st in &stats {
            let stage = {
                let sk = st.k();
                match &*sk {
                    Kind::Assign { exprs, .. } => Staged::Assign((**exprs).clone()),
                    Kind::SetListMulti { table, index, expr } if is_all_args(expr) => {
                        Staged::SetList(all_args_from(expr), table.clone(), index.clone())
                    }
                    _ => Staged::None,
                }
            };
            match stage {
                Staged::Assign(exprs) => {
                    let ne = expand_list(&exprs);
                    if let Kind::Assign { exprs, .. } = &mut *st.km() {
                        *exprs = Rc::new(ne);
                    }
                }
                Staged::SetList(kk, table, index) => {
                    if kk > n as i64 {
                        let e = open_tail(kk);
                        if let Kind::SetListMulti { expr, .. } = &mut *st.km() {
                            *expr = e;
                        }
                    } else {
                        let pv_start = (kk - 1).max(0) as usize;
                        let pvs: Vec<Var> = if pv_start < params.len() {
                            params[pv_start..].to_vec()
                        } else {
                            Vec::new()
                        };
                        for (i2, pv) in pvs.iter().enumerate() {
                            let idx = match &*index.k() {
                                Kind::Number(vv) => Number(num_add_num(vv, i2 as i64)),
                                _ => BinOp(
                                    "+",
                                    fresh_copy(&index),
                                    Number(Num::Int(Int128::from_i128(i2 as i128))),
                                ),
                            };
                            out.push(Assign(vec![Index(fresh_copy(&table), idx)], vec![v(pv)]));
                        }
                        let m = n as i64 - kk + 1;
                        let newidx = match &*index.k() {
                            Kind::Number(vv) => Number(num_add_num(vv, m)),
                            _ => BinOp(
                                "+",
                                index.clone(),
                                Number(Num::Int(Int128::from_i128(m as i128))),
                            ),
                        };
                        if let Kind::SetListMulti { index, expr, .. } = &mut *st.km() {
                            *index = newidx;
                            *expr = Vararg();
                        }
                    }
                }
                Staged::None => {}
            }
            out.push(st.clone());
        }
        rewrite_block(&out, &mut rw2);
        let term = b.borrow().term.clone();
        if let Some(Term::Ret(exprs)) = &term {
            let ne = expand_list(exprs);
            b.borrow_mut().term = Some(Term::Ret(ne));
        }
        let term_after = b.borrow().term.clone();
        if let Some(t) = term_after {
            b.borrow_mut().term = Some(rewrite_term(&t, &mut rw2));
        }
        b.borrow_mut().stats = out;
    }

    let rw3 = |e: &Node| -> Option<Node> {
        if is_all_args(e) {
            let k = all_args_from(e);
            return Some(if k <= n as i64 {
                v(&params[k as usize - 1])
            } else {
                Paren(Vararg())
            });
        }
        None
    };
    for b in &blocks {
        let stats = b.borrow().stats.clone();
        rewrite_block(&stats, &mut |e| rw3(e));
        let term_after = b.borrow().term.clone();
        if let Some(t) = term_after {
            b.borrow_mut().term = Some(rewrite_term(&t, &mut |e| rw3(e)));
        }
    }

    let mut fb = f.borrow_mut();
    fb.is_vararg = vararg || fr_is_vararg;
    fb.entry_defs = params;
    fb.cfg = Some(cfg);
}

// prostone - leakd.fr

#[derive(Clone)]
enum Used {
    Sel(Var, i64),
    MRef(Var),
}

fn collect_uses(e: &Node, uses: &mut HashMap<u64, Vec<Used>>, plain: &mut HashMap<u64, Vec<Node>>) {
    let mut names: Vec<Node> = Vec::new();
    expr_vars(e, &mut names);
    for n in names {
        let k = n.k();
        match &*k {
            Kind::SelectN { var, index } => {
                uses.entry(var_id(var))
                    .or_default()
                    .push(Used::Sel(var.clone(), *index));
            }
            Kind::MultiRef { var } => {
                uses.entry(var_id(var))
                    .or_default()
                    .push(Used::MRef(var.clone()));
            }
            Kind::Name { var: Some(var), .. } => {
                plain.entry(var_id(var)).or_default().push(n.clone());
            }
            _ => {}
        }
    }
}

pub fn expand_multi(f: &FuncRef) {
    let (cfg_opt, track_patched) = {
        let fb = f.borrow();
        (
            fb.cfg.clone(),
            fb.frame
                .as_ref()
                .map(|fr| fr.borrow().new_vm)
                .unwrap_or(false),
        )
    };
    let cfg = match cfg_opt {
        Some(c) => c,
        None => return,
    };
    let blocks = cfg.blocks();
    let mut uses: HashMap<u64, Vec<Used>> = HashMap::new();
    let mut plain: HashMap<u64, Vec<Node>> = HashMap::new();
    let mut patched: HashSet<u64> = HashSet::new();
    for b in &blocks {
        let stats = b.borrow().stats.clone();
        for s in &stats {
            if track_patched {
                if let Kind::Assign { targets, .. } = &*s.k() {
                    for tg in targets.iter() {
                        if let Kind::Index { obj, .. } = &*tg.k() {
                            if let Kind::Name { var: Some(vv), .. } = &*obj.k() {
                                patched.insert(var_id(vv));
                            }
                        }
                    }
                }
            }
            for e in stat_exprs(s) {
                collect_uses(&e, &mut uses, &mut plain);
            }
        }
        for e in term_exprs(b) {
            collect_uses(&e, &mut uses, &mut plain);
        }
    }
    let mut newvars: HashMap<u64, Vec<Var>> = HashMap::new();
    for b in &blocks {
        let stats = b.borrow().stats.clone();
        let mut out: Vec<Node> = Vec::new();
        for s in &stats {
            let (mvar, mexpr) = {
                let sk = s.k();
                match &*sk {
                    Kind::MultiAssign { var, expr } => (var.clone(), expr.clone()),
                    _ => {
                        drop(sk);
                        out.push(s.clone());
                        continue;
                    }
                }
            };
            let vid = var_id(&mvar);
            let us = uses.get(&vid).cloned().unwrap_or_default();
            let sel: Vec<(Var, i64)> = us
                .iter()
                .filter_map(|u| match u {
                    Used::Sel(v, i) => Some((v.clone(), *i)),
                    _ => None,
                })
                .collect();
            let mref: Vec<Var> = us
                .iter()
                .filter_map(|u| match u {
                    Used::MRef(v) => Some(v.clone()),
                    _ => None,
                })
                .collect();
            if patched.contains(&vid) {
                out.push(Assign(
                    vec![v(&mvar)],
                    vec![Call(
                        Index(Name("table", None), String("pack")),
                        vec![mexpr.clone()],
                    )],
                ));
                continue;
            }
            if us.is_empty() {
                if plain.get(&vid).map(|p| !p.is_empty()).unwrap_or(false) {
                    out.push(Assign(vec![v(&mvar)], vec![mexpr.clone()]));
                } else if matches!(&*mexpr.k(), Kind::Call { .. } | Kind::Method { .. }) {
                    out.push(CallStat(mexpr.clone()));
                } else {
                    out.push(Assign(
                        vec![v(&mkvar("_unused", "local"))],
                        vec![mexpr.clone()],
                    ));
                }
                continue;
            }
            if mref.is_empty() {
                let k = sel.iter().map(|(_, i)| *i).max().unwrap_or(0);
                let vs: Vec<Var> = (1..=k)
                    .map(|i| mkvar(&format!("{}_{}", var_name(&mvar), i), "tmp"))
                    .collect();
                newvars.insert(vid, vs.clone());
                out.push(Assign(vs.iter().map(v).collect(), vec![mexpr.clone()]));
                continue;
            }
            if !sel.is_empty() {
                let k = sel.iter().map(|(_, i)| *i).max().unwrap_or(0);
                let vs: Vec<Var> = (1..=k)
                    .map(|i| mkvar(&format!("{}_{}", var_name(&mvar), i), "tmp"))
                    .collect();
                newvars.insert(vid, vs);
            }
            out.push(s.clone());
        }
        b.borrow_mut().stats = out;
    }

    let mut rw = |e: &Node| -> Option<Node> {
        {
            let k = e.k();
            match &*k {
                Kind::MultiRef { var } if patched.contains(&var_id(var)) => {
                    return Some(Call(
                        Index(Name("table", None), String("unpack")),
                        vec![
                            v(var),
                            Number(Num::Int(Int128::from_i128(1))),
                            Index(v(var), String("n")),
                        ],
                    ));
                }
                Kind::SelectN { var, index } if patched.contains(&var_id(var)) => {
                    return Some(Index(
                        v(var),
                        Number(Num::Int(Int128::from_i128(*index as i128))),
                    ));
                }
                Kind::SelectN { var, index } if newvars.contains_key(&var_id(var)) => {
                    let vs = &newvars[&var_id(var)];
                    let i = (*index - 1).max(0) as usize;
                    if let Some(w) = vs.get(i) {
                        return Some(v(w));
                    }
                    return None;
                }
                _ => {}
            }
        }
        None
    };
    for b in &blocks {
        let stats = b.borrow().stats.clone();
        rewrite_block(&stats, &mut rw);
        let term_after = b.borrow().term.clone();
        if let Some(t) = term_after {
            b.borrow_mut().term = Some(rewrite_term(&t, &mut rw));
        }
    }
}

pub fn release_func_tree(root: &FuncRef) {
    use std::collections::HashSet;
    let mut stack: Vec<FuncRef> = vec![root.clone()];
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(f) = stack.pop() {
        if !seen.insert(Rc::as_ptr(&f) as *const u8 as usize) {
            continue;
        }
        let kids = f.borrow().children.clone();
        for k in &kids {
            stack.push(k.clone());
        }
        let mut b = f.borrow_mut();
        b.parent = None;
        b.children.clear();
        b.frame = None;
        b.frame_id = None;
        b.frame_vararg = false;
        b.webvars.clear();
        b.params.clear();
        b.entry_defs.clear();
        b.closure_web.clear();
        b.closure_captures.clear();
        b.cfg = None;
        b.body = None;
    }
}

pub fn ir_names(f: &FuncRef) -> Vec<Node> {
    if f.borrow().native {
        let body = f.borrow().body.clone().unwrap_or_default();
        return walk_block(&body)
            .into_iter()
            .filter(|n| matches!(&*n.k(), Kind::Name { .. }))
            .collect();
    }
    let mut out: Vec<Node> = Vec::new();
    let cfg = match f.borrow().cfg.clone() {
        Some(c) => c,
        None => return out,
    };
    for b in cfg.blocks() {
        let stats = b.borrow().stats.clone();
        for s in &stats {
            for e in stat_exprs(s) {
                expr_vars(&e, &mut out);
            }
            match &*s.k() {
                Kind::Assign { targets, .. } => {
                    for tg in targets.iter() {
                        if matches!(&*tg.k(), Kind::Name { .. }) {
                            out.push(tg.clone());
                        }
                    }
                }
                Kind::Close { var } => out.push(var.clone()),
                _ => {}
            }
        }
        for e in term_exprs(&b) {
            expr_vars(&e, &mut out);
        }
    }
    out
}

pub fn copy_cfg(cfg: &CFG) -> CFG {
    let blocks = cfg.blocks();
    let mut m: HashMap<u64, Block> = HashMap::new();
    for b in &blocks {
        let bd = b.borrow();
        let nb = BlockData::new(bd.stats.iter().map(fresh_copy).collect());
        nb.borrow_mut().tag = bd.tag.clone();
        m.insert(bd.id, nb);
    }
    for b in &blocks {
        let bd = b.borrow();
        let nb = m[&bd.id].clone();
        let term = bd.term.clone();
        let nt = match &term {
            Some(Term::Jump(t)) => Some(Term::Jump(m[&t.borrow().id].clone())),
            Some(Term::Cond(e, x, y)) => Some(Term::Cond(
                fresh_copy(e),
                m[&x.borrow().id].clone(),
                m[&y.borrow().id].clone(),
            )),
            Some(Term::Ret(exprs)) => Some(Term::Ret(exprs.iter().map(fresh_copy).collect())),
            Some(Term::ForIn(t)) => {
                let (a, c, x, y) = &**t;
                Some(Term::ForIn(Box::new((
                    a.iter().map(fresh_copy).collect(),
                    c.iter().map(fresh_copy).collect(),
                    m[&x.borrow().id].clone(),
                    m[&y.borrow().id].clone(),
                ))))
            }
            Some(Term::ForNum(t)) => {
                let (v0, c, x, y) = &**t;
                Some(Term::ForNum(Box::new((
                    fresh_copy(v0),
                    c.iter().map(fresh_copy).collect(),
                    m[&x.borrow().id].clone(),
                    m[&y.borrow().id].clone(),
                ))))
            }
            other => other.clone(),
        };
        nb.borrow_mut().term = nt;
    }
    CFG::new(m[&cfg.entry.borrow().id].clone())
}

fn ordered_keys<V>(eng: &Engine, map: &HashMap<u64, V>) -> Vec<u64> {
    let mut rank: HashMap<u64, usize> = HashMap::new();
    for (i, fr) in eng.frames.iter().enumerate() {
        let cid = crate::vm::engine::oid(&fr.borrow().closure);
        rank.entry(cid).or_insert(i);
    }
    let mut keys: Vec<u64> = map.keys().cloned().collect();
    keys.sort_by_key(|k| (rank.get(k).copied().unwrap_or(usize::MAX), *k));
    keys
}

fn native_func(eng: &Engine, key: u64, clo: &crate::vm::value::Value, idx: i64) -> Res<FuncRef> {
    let fn_ = Func::new();
    {
        let mut fb = fn_.borrow_mut();
        fb.key = Some(key);
        fb.native = true;
        fb.cfg = None;
        fb.webvars = Vec::new();
    }
    let func = crate::vm::native::convert_native(&eng.sample, clo, idx)?;
    let (body, is_vararg, pvars) = match &*func.k() {
        Kind::Function(fd) => (
            fd.body.clone(),
            fd.is_vararg,
            fd.pvars.clone().unwrap_or_default(),
        ),
        _ => return Err(MvError::Native("native function is not a function".into())),
    };
    {
        let mut fb = fn_.borrow_mut();
        fb.body = Some(body);
        fb.params = pvars;
        fb.is_vararg = is_vararg;
    }
    Ok(fn_)
}

pub fn build_tree(
    eng: &mut Engine,
    main_fr: &FrameRef,
    copy: bool,
) -> Res<(FuncRef, Vec<FuncRef>, HashMap<Key, FuncRef>)> {
    let mut all: Vec<FuncRef> = Vec::new();
    let mut funcs: Vec<(u64, FuncRef)> = Vec::new();
    let mut bykey: HashMap<Key, FuncRef> = HashMap::new();
    let mut key_order: Vec<Key> = Vec::new();

    let main = Func::new();
    {
        let mut m = main.borrow_mut();
        m.frame = Some(main_fr.clone());
        m.frame_id = Some(main_fr.borrow().n);
        m.frame_vararg = false;
        m.cfg = main_fr.borrow().cfg.clone();
    }
    all.push(main.clone());
    funcs.push((main_fr.borrow().n, main.clone()));

    let closure_objs = eng.closure_objs.clone();
    for key in ordered_keys(eng, &closure_objs) {
        let fr = match eng.frame_of.get(&key) {
            Some(f) => f.clone(),
            None => continue,
        };
        let fn_ = Func::new();
        {
            let mut fb = fn_.borrow_mut();
            fb.frame = Some(fr.clone());
            fb.frame_id = Some(fr.borrow().n);
            fb.key = Some(key);
            fb.cfg = fr.borrow().cfg.clone();
        }
        all.push(fn_.clone());
        funcs.push((fr.borrow().n, fn_.clone()));
        bykey.insert(Key::Id(key), fn_);
        key_order.push(Key::Id(key));
    }
    if copy {
        for fn_ in &all {
            let c = fn_.borrow().cfg.as_ref().map(copy_cfg);
            fn_.borrow_mut().cfg = c;
        }
    }

    let native_objs = eng.native_objs.clone();
    for key in ordered_keys(eng, &native_objs) {
        let (clo, idx) = native_objs[&key].clone();
        let fn_ = native_func(eng, key, &clo, idx)?;
        all.push(fn_.clone());
        bykey.insert(Key::Id(key), fn_);
        key_order.push(Key::Id(key));
    }

    if !eng.cff_objs.is_empty() {
        let cff_objs = eng.cff_objs.clone();
        for key in ordered_keys(eng, &cff_objs) {
            let (clo, idx) = cff_objs[&key].clone();
            if !eng._element_uses_vm(idx) {
                let fn_ = native_func(eng, key, &clo, idx)?;
                all.push(fn_.clone());
                bykey.insert(Key::Id(key), fn_);
                key_order.push(Key::Id(key));
                continue;
            }
            let (top, conv) = crate::flattening::cffir::convert_vm_element(&eng.sample, &clo, idx)?;
            let fn_ = Func::new();
            {
                let tb = top.borrow();
                let mut fb = fn_.borrow_mut();
                fb.frame = Some(tb.data.clone());
                fb.frame_id = Some(tb.data.borrow().n);
                fb.frame_vararg = tb.is_vararg;
                fb.key = Some(key);
                fb.cfg = tb.cfg.clone();
            }
            all.push(fn_.clone());
            funcs.push((top.borrow().data.borrow().n, fn_.clone()));
            bykey.insert(Key::Id(key), fn_);
            key_order.push(Key::Id(key));
            for fr in &conv.frames {
                if Rc::ptr_eq(fr, &top) {
                    continue;
                }
                let cfn = Func::new();
                {
                    let cb = fr.borrow();
                    let mut fb = cfn.borrow_mut();
                    fb.frame = Some(cb.data.clone());
                    fb.frame_id = Some(cb.data.borrow().n);
                    fb.frame_vararg = cb.is_vararg;
                    fb.key = cb.key;
                    fb.cfg = cb.cfg.clone();
                }
                all.push(cfn.clone());
                funcs.push((fr.borrow().data.borrow().n, cfn.clone()));
                if let Some(k) = fr.borrow().key {
                    bykey.insert(Key::Id(k), cfn);
                    key_order.push(Key::Id(k));
                }
            }
            for (pfr, kids) in &conv.children {
                let pfn = frame_lookup(&funcs, &pfr.borrow().data.borrow().n);
                for (_, ch) in kids {
                    let cfn = frame_lookup(&funcs, &ch.borrow().data.borrow().n)
                        .expect("converted child frame");
                    if let Some(pfn) = &pfn {
                        cfn.borrow_mut().parent = Some(pfn.clone());
                        pfn.borrow_mut().add_child(cfn);
                    }
                }
            }
            for (nkey, func_ast, pfr) in &conv.native_children {
                let nfn = Func::new();
                let (body, pvars, is_vararg) = match &*func_ast.k() {
                    Kind::Function(fd) => (
                        fd.body.clone(),
                        fd.pvars.clone().unwrap_or_default(),
                        fd.is_vararg,
                    ),
                    _ => (Vec::new(), Vec::new(), false),
                };
                {
                    let mut fb = nfn.borrow_mut();
                    fb.key = Some(*nkey);
                    fb.native = true;
                    fb.body = Some(body);
                    fb.params = pvars;
                    fb.is_vararg = is_vararg;
                    fb.webvars = Vec::new();
                }
                all.push(nfn.clone());
                bykey.insert(Key::Id(*nkey), nfn.clone());
                key_order.push(Key::Id(*nkey));
                if let Some(p) = frame_lookup(&funcs, &pfr.borrow().data.borrow().n) {
                    nfn.borrow_mut().parent = Some(p.clone());
                    p.borrow_mut().add_child(nfn);
                }
            }
        }
    }

    for key in &key_order {
        let fn_ = match bykey.get(key) {
            Some(f) => f.clone(),
            None => continue,
        };
        let koid = match key {
            Key::Id(k) => *k,
            _ => continue,
        };
        let pfr = match eng.closure_parent.get(&koid) {
            Some(p) => p.clone(),
            None => continue,
        };
        let pfr = match pfr {
            Some(p) => p,
            None => continue,
        };
        let n = pfr.borrow().n;
        let p = match frame_lookup(&funcs, &n) {
            Some(p) => p,
            None => {
                return Err(MvError::Decomp("closure without parent".into()));
            }
        };
        fn_.borrow_mut().parent = Some(p.clone());
        p.borrow_mut().add_child(fn_.clone());
    }

    link_captures(&all)?;
    Ok((main, all, bykey))
}

// Made by prostone - leakd.fr

fn frame_lookup(funcs: &[(u64, FuncRef)], n: &u64) -> Option<FuncRef> {
    funcs.iter().find(|(id, _)| id == n).map(|(_, f)| f.clone())
}

pub fn link_captures(all: &[FuncRef]) -> Res<()> {
    for fn_ in all {
        fn_.borrow_mut().closure_captures = Vec::new();
    }
    let mut by_frame: Vec<(u64, FuncRef)> = Vec::new();
    for f in all {
        if let Some(fid) = f.borrow().frame_id {
            by_frame.push((fid, f.clone()));
        }
    }
    for fn_ in all {
        for n in ir_names(fn_) {
            let v = match &*n.k() {
                Kind::Name { var: Some(v), .. } => v.clone(),
                _ => continue,
            };
            let (is_irv, kind, vfid) = {
                let d = v.borrow();
                (
                    d.is_ir,
                    d.kind.to_string(),
                    d.frame.as_ref().map(|f| f.borrow().n),
                )
            };
            if !is_irv || kind != "reg" {
                continue;
            }
            if vfid.is_some() && vfid == func_frame_id(fn_) {
                continue;
            }
            let owner = match vfid {
                Some(id) => match frame_lookup(&by_frame, &id) {
                    Some(o) => o,
                    None => continue,
                },
                None => continue,
            };
            owner.borrow_mut().captured.insert(var_id(&v));
            let mut c = fn_.clone();
            loop {
                let parent = c.borrow().parent.clone();
                match parent {
                    Some(p) => {
                        if Rc::ptr_eq(&p, &owner) {
                            break;
                        }
                        c = p;
                    }
                    None => {
                        return Err(MvError::Decomp(
                            "captured variable from a non-enclosing function".into(),
                        ))
                    }
                }
            }
            let ckey = { c.borrow().key };
            if let Some(key) = ckey {
                owner.borrow_mut().captures_add(key, v.clone());
            }
        }
    }
    Ok(())
}

pub fn subtree(f: &FuncRef) -> Vec<FuncRef> {
    let mut out = vec![f.clone()];
    let children = f.borrow().children.clone();
    for c in &children {
        out.extend(subtree(c));
    }
    out
}

pub fn map_vars(funcs: &[FuncRef], mapping: &HashMap<u64, Var>) {
    let mut rw = |e: &Node| -> Option<Node> {
        if let Kind::Name { var: Some(vv), .. } = &*e.k() {
            if let Some(w) = mapping.get(&var_id(vv)) {
                return Some(Name(&var_name(w), Some(w.clone())));
            }
        }
        None
    };
    for g in funcs {
        if g.borrow().native {
            let body = g.borrow().body.clone().unwrap_or_default();
            for n in walk_block(&body) {
                let mapped = {
                    let k = n.k();
                    match &*k {
                        Kind::Name { var: Some(vv), .. } => mapping.get(&var_id(vv)).cloned(),
                        _ => None,
                    }
                };
                if let Some(w) = mapped {
                    if let Kind::Name { var, name } = &mut *n.km() {
                        *var = Some(w.clone());
                        *name = var_name(&w).into();
                    }
                }
            }
            continue;
        }
        let cfg = match g.borrow().cfg.clone() {
            Some(c) => c,
            None => continue,
        };
        for b in cfg.blocks() {
            let stats = b.borrow().stats.clone();
            for s in &stats {
                match &*s.k() {
                    Kind::Assign { targets, .. } => {
                        for tg in targets.iter() {
                            let mapped = {
                                let k = tg.k();
                                match &*k {
                                    Kind::Name { var: Some(vv), .. } => {
                                        mapping.get(&var_id(vv)).cloned()
                                    }
                                    _ => None,
                                }
                            };
                            if let Some(w) = mapped {
                                if let Kind::Name { var, name } = &mut *tg.km() {
                                    *var = Some(w.clone());
                                    *name = var_name(&w).into();
                                }
                            }
                        }
                    }
                    Kind::Close { var } => {
                        let cur = match &*var.k() {
                            Kind::Name { var: Some(vv), .. } => Some(vv.clone()),
                            _ => None,
                        };
                        if let Some(vv) = cur {
                            if let Some(w) = mapping.get(&var_id(&vv)) {
                                if let Kind::Close { var } = &mut *s.km() {
                                    *var = Name(&var_name(w), Some(w.clone()));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            rewrite_block(&stats, &mut rw);
            let term_after = b.borrow().term.clone();
            if let Some(t) = term_after {
                b.borrow_mut().term = Some(rewrite_term(&t, &mut rw));
            }
        }
    }
}

pub fn compute_extern(f: &FuncRef) {
    let mut ext: HashSet<u64> = HashSet::new();
    let fid = func_frame_id(f);
    for n in ir_names(f) {
        let v = match &*n.k() {
            Kind::Name { var: Some(v), .. } => v.clone(),
            _ => continue,
        };
        let (kind, vfid, info_func) = {
            let d = v.borrow();
            (
                d.kind.to_string(),
                d.frame.as_ref().map(|fr| fr.borrow().n),
                d.info.as_ref().and_then(|i| i.func.clone()),
            )
        };
        if kind == "reg" && !(vfid.is_some() && vfid == fid) {
            ext.insert(var_id(&v));
        } else if let Some(ff) = info_func {
            if !Rc::ptr_eq(&ff, f) {
                ext.insert(var_id(&v));
            }
        }
    }
    f.borrow_mut().extern_vars = ext;
}

fn split_func_webs(f: &FuncRef) -> Res<()> {
    let (cfg, params, entry_defs, captured, extern_vars, ccaps, children) = {
        let fb = f.borrow();
        let cfg = match fb.cfg.clone() {
            Some(c) => c,
            None => return Ok(()),
        };
        (
            cfg,
            fb.params.clone(),
            fb.entry_defs.clone(),
            fb.captured.clone(),
            fb.extern_vars.clone(),
            fb.closure_captures.clone(),
            fb.children.clone(),
        )
    };
    let mut af = crate::ir::dataflow::AnalysisFunc::new(cfg);
    af.params = params;
    af.entry_defs = entry_defs;
    af.captured = captured;
    af.extern_vars = extern_vars;
    for (k, vs) in ccaps {
        af.closure_captures.insert(Key::Id(k), vs);
    }
    for c in &children {
        let cb = c.borrow();
        af.add_child(cb.key.map(Key::Id), !cb.children.is_empty());
    }
    let afref = Rc::new(RefCell::new(af));
    let an = crate::ir::dataflow::split_webs(afref.clone());
    let (new_params, new_entry, webvars, cw) = {
        let a = afref.borrow();
        (
            a.params.clone(),
            a.entry_defs.clone(),
            a.webvars.clone(),
            a.closure_web
                .iter()
                .map(|(k, w)| (k.clone(), w.clone()))
                .collect::<Vec<_>>(),
        )
    };
    drop(an);
    {
        let mut fb = f.borrow_mut();
        fb.params = new_params;
        fb.entry_defs = new_entry;
        fb.webvars = webvars;
        fb.closure_web = cw
            .into_iter()
            .filter_map(|((k, vid), w)| match k {
                Key::Id(k) => Some(((k, vid), w)),
                _ => None,
            })
            .collect();
    }
    Ok(())
}

pub fn analyse_tree(main: &FuncRef) -> Vec<FuncRef> {
    let mut order: Vec<FuncRef> = vec![main.clone()];
    let mut i = 0;
    while i < order.len() {
        let f = order[i].clone();
        i += 1;
        if f.borrow().native {
            continue;
        }
        prepare(&f);
        expand_multi(&f);
        compute_extern(&f);
        let _ = split_func_webs(&f);
        {
            let webvars = f.borrow().webvars.clone();
            for w in webvars {
                let mut wb = w.borrow_mut();
                if wb.info.is_none() {
                    wb.info = Some(Box::new(VarInfo::default()));
                }
                if let Some(info) = wb.info.as_mut() {
                    info.func = Some(f.clone());
                }
            }
        }
        let children = f.borrow().children.clone();
        for c in &children {
            let mapping: HashMap<u64, Var> = {
                let ck = match c.borrow().key {
                    Some(k) => k,
                    None => 0,
                };
                let fb = f.borrow();
                let mut m: HashMap<u64, Var> = HashMap::new();
                if let Some(caps) = fb.captures_get(ck) {
                    for vv in caps {
                        if let Some(w) = fb.closure_web_get(ck, var_id(vv)) {
                            m.insert(var_id(vv), w.clone());
                        }
                    }
                }
                m
            };
            if !mapping.is_empty() {
                map_vars(&subtree(c), &mapping);
            }
            order.push(c.clone());
        }
        let mut web_caps: Vec<(u64, Vec<Var>)> = Vec::new();
        {
            let fb = f.borrow();
            for ((key, _), w) in &fb.closure_web {
                let wid = var_id(w);
                if let Some((_, list)) = web_caps.iter_mut().find(|(k, _)| k == key) {
                    if !list.iter().any(|x| var_id(x) == wid) {
                        list.push(w.clone());
                    }
                } else {
                    web_caps.push((*key, vec![w.clone()]));
                }
            }
        }
        let mut captured: HashSet<u64> = HashSet::new();
        for (_, ws) in &web_caps {
            for w in ws {
                captured.insert(var_id(w));
            }
        }
        {
            for w in f.borrow().webvars.clone() {
                let cap = w
                    .borrow()
                    .info
                    .as_ref()
                    .map(|i| i.captured)
                    .unwrap_or(false);
                if cap {
                    captured.insert(var_id(&w));
                }
            }
        }
        {
            let mut fb = f.borrow_mut();
            fb.closure_captures = web_caps;
            fb.captured = captured;
        }
    }
    order
}

pub fn release_frames(
    main: &FuncRef,
    funcs: &[FuncRef],
    bykey: &std::collections::HashMap<Key, FuncRef>,
) {
    let mut seen: std::collections::HashSet<u64> = std::collections::HashSet::new();
    let all = std::iter::once(main)
        .chain(funcs.iter())
        .chain(bykey.values());
    for f in all {
        let fr = f.borrow().frame.clone();
        let fr = match fr {
            Some(fr) => fr,
            None => continue,
        };
        if !seen.insert(fr.borrow().n) {
            continue;
        }
        let regs = {
            let mut b = fr.borrow_mut();
            b.closure = crate::vm::value::Value::Nil;
            b.ctx = crate::vm::value::Value::Nil;
            b.loop_args.clear();
            b.loop_args.shrink_to_fit();
            b.entry_ir.clear();
            b.entry_ir.shrink_to_fit();
            b.cfg = None;
            b.unit_temp_pools.clear();
            b.unit_temp_pools.shrink_to_fit();
            b.hints = std::rc::Rc::new(std::cell::RefCell::new(std::collections::HashMap::new()));
            b.node_for_ctx = None;
            b.regs.clone()
        };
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
        r.consumed = false;
    }
}

// prostone @ leakd.fr
