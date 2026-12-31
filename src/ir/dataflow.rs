// prostone - leakd.fr

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::Hash;
use std::rc::Rc;

use crate::decompile::decomp_util::{
    closures_in, expr_vars, has_call, mkvar, rewrite_block, rewrite_term, stat_defs, stat_exprs,
    term_defs, term_exprs,
};
use crate::ir::cfg::{Block, Term, CFG};
use crate::ir::ssa::Version;
use crate::ir::var::{var_id, var_name, Var, VarInfo};
use crate::syntax::ast::{self, Key, Kind, Node};

#[derive(Clone)]
pub struct OrderedMap<K: Eq + Hash + Clone, V> {
    entries: Vec<(K, V)>,
    index: HashMap<K, usize>,
}

impl<K: Eq + Hash + Clone, V> Default for OrderedMap<K, V> {
    fn default() -> Self {
        OrderedMap::new()
    }
}

impl<K: Eq + Hash + Clone, V> OrderedMap<K, V> {
    pub fn new() -> OrderedMap<K, V> {
        OrderedMap {
            entries: Vec::new(),
            index: HashMap::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn insert(&mut self, k: K, v: V) {
        if let Some(&i) = self.index.get(&k) {
            self.entries[i].1 = v;
        } else {
            self.index.insert(k.clone(), self.entries.len());
            self.entries.push((k, v));
        }
    }

    pub fn get(&self, k: &K) -> Option<&V> {
        self.index.get(k).map(|&i| &self.entries[i].1)
    }

    pub fn get_mut(&mut self, k: &K) -> Option<&mut V> {
        match self.index.get(k).copied() {
            Some(i) => Some(&mut self.entries[i].1),
            None => None,
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter().map(|(k, v)| (k, v))
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|(_, v)| v)
    }
}

pub type VarSet = HashSet<u64>;

pub type VarMap = HashMap<u64, Var>;

fn varset_eq(a: &VarMap, b: &VarMap) -> bool {
    a.len() == b.len() && a.keys().all(|k| b.contains_key(k))
}

#[derive(Clone, Default)]
pub struct UF {
    pub p: HashMap<i64, i64>,
}

impl UF {
    pub fn new() -> UF {
        UF { p: HashMap::new() }
    }

    pub fn find(&mut self, x: i64) -> i64 {
        let mut r = x;
        loop {
            match self.p.get(&r) {
                Some(&p) if p != r => r = p,
                _ => break,
            }
        }
        let mut cur = x;
        loop {
            match self.p.get(&cur) {
                Some(&p) if p != r => {
                    self.p.insert(cur, r);
                    cur = p;
                }
                _ => break,
            }
        }
        r
    }

    pub fn union(&mut self, a: i64, b: i64) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.p.insert(ra, rb);
        }
    }
}

#[derive(Clone)]
pub struct Chain {
    pub d: DefRef,
}

#[derive(Clone)]
pub enum CapKey {
    None,
    Chain(Chain),
    Proto(Key),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefKind {
    Def,
    MayDef,
    Kill,
    Entry,
}

pub const MAYDEF_ID: i64 = -1;

pub struct DefSite {
    pub id: i64,
    pub var: Option<Var>,
    pub kind: DefKind,
    pub block: Option<Block>,
    pub index: i64,
    pub stat: Option<Node>,
}

impl DefSite {
    pub fn var(&self) -> &Var {
        self.var.as_ref().expect("DefSite without a variable")
    }
}

pub type DefRef = Rc<DefSite>;

pub fn maydef() -> DefRef {
    thread_local! {
        static MARKER: DefRef = Rc::new(DefSite {
            id: MAYDEF_ID,
            var: None,
            kind: DefKind::MayDef,
            block: None,
            index: -1,
            stat: None,
        });
    }
    MARKER.with(|m| m.clone())
}

pub type DefSet = BTreeMap<i64, DefRef>;

pub fn defset_singleton(d: &DefRef) -> DefSet {
    let mut s = DefSet::new();
    s.insert(d.id, d.clone());
    s
}

pub fn defset_union(a: &mut DefSet, b: &DefSet) {
    for (k, v) in b {
        a.insert(*k, v.clone());
    }
}

pub fn defset_is_subset(a: &DefSet, b: &DefSet) -> bool {
    a.keys().all(|k| b.contains_key(k))
}

pub fn defset_eq(a: &DefSet, b: &DefSet) -> bool {
    a.len() == b.len() && a.keys().all(|k| b.contains_key(k))
}

#[derive(Clone)]
pub enum Event {
    Use(Node),
    Def(DefRef),
    CapUse(Var, CapKey),
}

#[derive(Clone)]
pub struct AnalysisChild {
    pub key: Option<Key>,
    pub has_children: bool,
}

pub type AnalysisFuncRef = Rc<RefCell<AnalysisFunc>>;

pub struct AnalysisFunc {
    pub cfg: CFG,
    pub params: Vec<Var>,
    pub entry_defs: Vec<Var>,
    pub captured: HashSet<u64>,
    pub extern_vars: HashSet<u64>,
    pub closure_captures: OrderedMap<Key, Vec<Var>>,
    pub children: Vec<AnalysisChild>,
    pub closure_web: OrderedMap<(Key, u64), Var>,
    pub webvars: Vec<Var>,
}

impl AnalysisFunc {
    pub fn new(cfg: CFG) -> AnalysisFunc {
        AnalysisFunc {
            cfg,
            params: Vec::new(),
            entry_defs: Vec::new(),
            captured: HashSet::new(),
            extern_vars: HashSet::new(),
            closure_captures: OrderedMap::new(),
            children: Vec::new(),
            closure_web: OrderedMap::new(),
            webvars: Vec::new(),
        }
    }

    pub fn add_child(&mut self, key: Option<Key>, has_children: bool) {
        self.children.push(AnalysisChild { key, has_children });
    }
}

pub trait HasCfg {
    fn cfg(&self) -> Option<&CFG>;
}

impl HasCfg for CFG {
    fn cfg(&self) -> Option<&CFG> {
        Some(self)
    }
}

impl HasCfg for AnalysisFunc {
    fn cfg(&self) -> Option<&CFG> {
        Some(&self.cfg)
    }
}

thread_local! {
    static TRANSIENT_CALLS: RefCell<HashSet<String>> = RefCell::new(
        ["pcall", "xpcall"].iter().map(|s| s.to_string()).collect(),
    );
}

const _ENV_NAMES: &[&str] = &["setfenv"];

pub fn set_transient_calls(names: HashSet<String>) {
    TRANSIENT_CALLS.with(|c| *c.borrow_mut() = names);
}

pub fn is_transient_call(name: &str) -> bool {
    TRANSIENT_CALLS.with(|c| c.borrow().contains(name))
}

fn no_transient_calls() -> bool {
    TRANSIENT_CALLS.with(|c| c.borrow().is_empty())
}

pub fn chunk_redefines<'a, F: HasCfg + 'a>(
    funcs: impl IntoIterator<Item = &'a F>,
    names: &HashSet<String>,
) -> HashSet<String> {
    let mut out: HashSet<String> = HashSet::new();
    for f in funcs {
        let cfg = match f.cfg() {
            Some(c) => c,
            None => continue,
        };
        for b in cfg.blocks() {
            let mut roots: Vec<Node> = b.borrow().stats.clone();
            roots.extend(term_exprs(&b));
            for r in &roots {
                for n in ast::walk(r) {
                    match &*n.k() {
                        Kind::Str(s) => {
                            if names.contains(&s.to_string()) {
                                out.insert(s.to_string());
                            }
                        }
                        Kind::Name { var: None, name } => {
                            if _ENV_NAMES.contains(&&**name) {
                                return names.clone();
                            }
                        }
                        Kind::Assign { targets, .. } => {
                            for tg in targets.iter() {
                                if let Kind::Name { var: None, name } = &*tg.k() {
                                    if names.contains(&**name) {
                                        out.insert(name.to_string());
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    out
}

pub(crate) fn node_var(n: &Node) -> Option<Var> {
    match &*n.k() {
        Kind::Name { var, .. } => var.clone(),
        Kind::MultiRef { var } => Some(var.clone()),
        Kind::SelectN { var, .. } => Some(var.clone()),
        _ => None,
    }
}

fn closure_proto(c: &Node) -> Option<Key> {
    match &*c.k() {
        Kind::ClosureExpr(d) => d.proto.clone(),
        _ => None,
    }
}

fn proto_key(proto: &Option<Key>) -> CapKey {
    match proto {
        Some(k) => CapKey::Proto(k.clone()),
        None => CapKey::None,
    }
}

fn _occurrences(s: &Node, v: &Var) -> usize {
    let mut count = 0;
    for e in stat_exprs(s) {
        let mut ns: Vec<Node> = Vec::new();
        expr_vars(&e, &mut ns);
        for n in &ns {
            if let Some(nv) = node_var(n) {
                if Rc::ptr_eq(&nv, v) {
                    count += 1;
                }
            }
        }
    }
    count
}

fn _global_held(b: &Block, i: usize, e: &Node, local: &VarSet) -> Option<String> {
    let stats = b.borrow().stats.clone();
    let mut i = i;
    let mut cur = e.clone();
    for _ in 0..6 {
        let v = match &*cur.k() {
            Kind::Name { var: None, name } => return Some(name.to_string()),
            Kind::Name { var: Some(v), .. } => v.clone(),
            _ => return None,
        };
        if !local.contains(&var_id(&v)) {
            return None;
        }
        let mut src: Option<Node> = None;
        for k in (0..i).rev() {
            let s = &stats[k];
            if stat_defs(s).iter().any(|d| Rc::ptr_eq(d, &v)) {
                if let Kind::Assign { targets, exprs } = &*s.k() {
                    if targets.len() == 1 && exprs.len() == 1 {
                        src = Some(exprs[0].clone());
                        i = k;
                    }
                }
                break;
            }
        }
        match src {
            Some(x) => cur = x,
            None => return None,
        }
    }
    None
}

fn _capture_starts(f: &AnalysisFunc) -> HashMap<u64, Vec<(Block, usize)>> {
    let cc = &f.closure_captures;
    let mut starts: HashMap<u64, Vec<(Block, usize)>> = HashMap::new();
    for b in f.cfg.blocks() {
        let stats = b.borrow().stats.clone();
        for (i, st) in stats.iter().enumerate() {
            let mut regs: HashSet<u64> = HashSet::new();
            for e in stat_exprs(st) {
                let mut cs: Vec<Node> = Vec::new();
                closures_in(&e, &mut cs);
                for c in &cs {
                    if let Some(k) = closure_proto(c) {
                        if let Some(caps) = cc.get(&k) {
                            for v in caps {
                                regs.insert(var_id(v));
                            }
                        }
                    }
                }
            }
            for vid in regs {
                starts.entry(vid).or_default().push((b.clone(), i + 1));
            }
        }
        let mut regs: HashSet<u64> = HashSet::new();
        for e in term_exprs(&b) {
            let mut cs: Vec<Node> = Vec::new();
            closures_in(&e, &mut cs);
            for c in &cs {
                if let Some(k) = closure_proto(c) {
                    if let Some(caps) = cc.get(&k) {
                        for v in caps {
                            regs.insert(var_id(v));
                        }
                    }
                }
            }
        }
        if !regs.is_empty() {
            let succ: Vec<(Block, usize)> =
                b.borrow().succs().into_iter().map(|x| (x, 0)).collect();
            for vid in regs {
                starts.entry(vid).or_default().extend(succ.iter().cloned());
            }
        }
    }
    starts
}

// Made by prostone - leakd.fr

fn _open_capture_reaches(
    _f: &AnalysisFunc,
    r: &Var,
    b0: &Block,
    i0: usize,
    starts: &HashMap<u64, Vec<(Block, usize)>>,
) -> bool {
    let mut work: Vec<(Block, usize)> = starts.get(&var_id(r)).cloned().unwrap_or_default();
    let mut entered: HashSet<u64> = HashSet::new();
    while let Some((b, i)) = work.pop() {
        if i == 0 {
            let bid = b.borrow().id;
            if !entered.insert(bid) {
                continue;
            }
        }
        let stats = b.borrow().stats.clone();
        let mut closed = false;
        for j in i..stats.len() {
            if Rc::ptr_eq(&b, b0) && j == i0 {
                return true;
            }
            if let Kind::Close { var } = &*stats[j].k() {
                if let Some(v) = node_var(var) {
                    if Rc::ptr_eq(&v, r) {
                        closed = true;
                        break;
                    }
                }
            }
        }
        if !closed {
            for x in b.borrow().succs() {
                work.push((x, 0));
            }
        }
    }
    false
}

fn _is_copy(s: &Node) -> bool {
    match &*s.k() {
        Kind::Assign { targets, exprs } => {
            if targets.len() != 1 || exprs.len() != 1 {
                return false;
            }
            let t = match &*targets[0].k() {
                Kind::Name { var: Some(_), .. } => true,
                _ => false,
            };
            let e = match &*exprs[0].k() {
                Kind::Name { var: Some(_), .. } => true,
                _ => false,
            };
            t && e
        }
        _ => false,
    }
}

fn _dead_after(b: &Block, j: usize, r: &Var, live_in: &HashMap<u64, HashSet<u64>>) -> bool {
    let stats = b.borrow().stats.clone();
    for s in stats.iter().skip(j + 1) {
        if _occurrences(s, r) > 0 {
            return false;
        }
        if stat_defs(s).iter().any(|d| Rc::ptr_eq(d, r)) {
            return true;
        }
    }
    for e in term_exprs(b) {
        let mut ns: Vec<Node> = Vec::new();
        expr_vars(&e, &mut ns);
        if ns
            .iter()
            .any(|n| node_var(n).map(|v| Rc::ptr_eq(&v, r)).unwrap_or(false))
        {
            return false;
        }
    }
    if term_defs(b).iter().any(|d| Rc::ptr_eq(d, r)) {
        return true;
    }
    !b.borrow().succs().iter().any(|x| {
        live_in
            .get(&x.borrow().id)
            .map(|s| s.contains(&var_id(r)))
            .unwrap_or(false)
    })
}

fn stat_call(s: &Node) -> Option<Node> {
    match &*s.k() {
        Kind::CallStat { call } => Some(call.clone()),
        Kind::Assign { exprs, .. } if exprs.len() == 1 => Some(exprs[0].clone()),
        Kind::MultiAssign { expr, .. } => Some(expr.clone()),
        _ => None,
    }
}

#[derive(Clone)]
struct Cand {
    b: Block,
    i: usize,
    j: usize,
    alias: Vec<Var>,
}

pub fn transient_closures(f: &AnalysisFunc, local: &VarSet) -> HashMap<u64, u64> {
    if no_transient_calls() || f.captured.is_empty() {
        return HashMap::new();
    }
    let mut kids: HashMap<Option<Key>, bool> = HashMap::new();
    for ch in &f.children {
        kids.insert(ch.key.clone(), ch.has_children);
    }
    let mut held: HashSet<u64> = HashSet::new();
    for (_k, caps) in f.closure_captures.iter() {
        for v in caps {
            held.insert(var_id(v));
        }
    }
    let mut cands: Vec<Cand> = Vec::new();
    let mut starts: Option<HashMap<u64, Vec<(Block, usize)>>> = None;
    for b in f.cfg.blocks() {
        let st = b.borrow().stats.clone();
        for i in 0..st.len().saturating_sub(1) {
            let s = &st[i];
            let sk = s.k();
            let (tg, ex) = match &*sk {
                Kind::Assign { targets, exprs } => {
                    if targets.len() != 1 || exprs.len() != 1 {
                        continue;
                    }
                    (&targets[0], &exprs[0])
                }
                _ => continue,
            };
            let r = match &*tg.k() {
                Kind::Name { var: Some(v), .. } => v.clone(),
                _ => continue,
            };
            let proto = match &*ex.k() {
                Kind::ClosureExpr(d) => d.proto.clone(),
                _ => continue,
            };
            let has_children = match kids.get(&proto) {
                Some(h) => *h,
                None => continue,
            };
            if !local.contains(&var_id(&r)) || has_children {
                continue;
            }
            if held.contains(&var_id(&r)) {
                if starts.is_none() {
                    starts = Some(_capture_starts(f));
                }
                if _open_capture_reaches(f, &r, &b, i, starts.as_ref().unwrap()) {
                    continue;
                }
            }
            let mut alias: Vec<Var> = vec![r.clone()];
            let mut j = i + 1;
            while j < st.len().saturating_sub(1) && _is_copy(&st[j]) {
                let tvar = match &*st[j].k() {
                    Kind::Assign { targets, .. } => match &*targets[0].k() {
                        Kind::Name { var: Some(v), .. } => v.clone(),
                        _ => break,
                    },
                    _ => break,
                };
                if alias.iter().any(|a| Rc::ptr_eq(a, &tvar)) {
                    break;
                }
                let evar = match &*st[j].k() {
                    Kind::Assign { exprs, .. } => match &*exprs[0].k() {
                        Kind::Name { var: Some(v), .. } => v.clone(),
                        _ => break,
                    },
                    _ => break,
                };
                if alias.iter().any(|a| Rc::ptr_eq(a, &evar)) {
                    alias.push(tvar);
                }
                j += 1;
            }
            let nxt = &st[j];
            let call = match stat_call(nxt) {
                Some(c) => c,
                None => continue,
            };
            let (args, func) = match &*call.k() {
                Kind::Call { args, func } => (args.clone(), func.clone()),
                _ => continue,
            };
            if args.is_empty() {
                continue;
            }
            let arg0 = match &*args[0].k() {
                Kind::Name { var: Some(v), .. } => v.clone(),
                _ => continue,
            };
            if !alias.iter().any(|a| Rc::ptr_eq(a, &arg0)) {
                continue;
            }
            let total: usize = alias.iter().map(|a| _occurrences(nxt, a)).sum();
            if total != 1 {
                continue;
            }
            let ndefs = stat_defs(nxt);
            if alias.iter().any(|a| ndefs.iter().any(|d| Rc::ptr_eq(a, d))) {
                continue;
            }
            let mut too_many = false;
            for a in &alias {
                let mut cnt = 0;
                for x in &st[i + 1..j] {
                    cnt += _occurrences(x, a);
                }
                if cnt > 1 {
                    too_many = true;
                    break;
                }
            }
            if too_many {
                continue;
            }
            let held_name = _global_held(&b, j, &func, local);
            match held_name {
                Some(n) if is_transient_call(&n) => {}
                _ => continue,
            }
            cands.push(Cand {
                b: b.clone(),
                i,
                j,
                alias,
            });
        }
    }
    if cands.is_empty() {
        return HashMap::new();
    }
    let mut regs: HashSet<u64> = HashSet::new();
    for c in &cands {
        for a in &c.alias {
            regs.insert(var_id(a));
        }
    }
    let blocks = f.cfg.blocks();
    let mut live_in: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut use_def: HashMap<u64, (HashSet<u64>, HashSet<u64>)> = HashMap::new();
    for b in &blocks {
        let bid = b.borrow().id;
        let mut ue: HashSet<u64> = HashSet::new();
        let mut df: HashSet<u64> = HashSet::new();
        for s in b.borrow().stats.iter() {
            for e in stat_exprs(s) {
                let mut ns: Vec<Node> = Vec::new();
                expr_vars(&e, &mut ns);
                for n in &ns {
                    if let Some(v) = node_var(n) {
                        let vid = var_id(&v);
                        if regs.contains(&vid) && !df.contains(&vid) {
                            ue.insert(vid);
                        }
                    }
                }
            }
            for v in stat_defs(s) {
                let vid = var_id(&v);
                if regs.contains(&vid) {
                    df.insert(vid);
                }
            }
        }
        for e in term_exprs(b) {
            let mut ns: Vec<Node> = Vec::new();
            expr_vars(&e, &mut ns);
            for n in &ns {
                if let Some(v) = node_var(n) {
                    let vid = var_id(&v);
                    if regs.contains(&vid) && !df.contains(&vid) {
                        ue.insert(vid);
                    }
                }
            }
        }
        for v in term_defs(b) {
            let vid = var_id(&v);
            if regs.contains(&vid) {
                df.insert(vid);
            }
        }
        use_def.insert(bid, (ue.clone(), df));
        live_in.insert(bid, ue);
    }
    loop {
        let mut changed = false;
        for b in blocks.iter().rev() {
            let bid = b.borrow().id;
            let mut out: HashSet<u64> = HashSet::new();
            for x in b.borrow().succs() {
                if let Some(li) = live_in.get(&x.borrow().id) {
                    out.extend(li.iter().copied());
                }
            }
            let (ue, df) = use_def.get(&bid).unwrap();
            let mut new: HashSet<u64> = ue.clone();
            for v in out {
                if !df.contains(&v) {
                    new.insert(v);
                }
            }
            if new != *live_in.get(&bid).unwrap() {
                live_in.insert(bid, new);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut res: HashMap<u64, u64> = HashMap::new();
    for c in &cands {
        if c.alias.iter().all(|r| _dead_after(&c.b, c.j, r, &live_in)) {
            let stats = c.b.borrow();
            res.insert(stats.stats[c.i].id, stats.stats[c.j].id);
        }
    }
    res
}

pub type UpdCache = HashMap<i64, Vec<(Option<Node>, Vec<DefRef>)>>;

pub struct Analysis {
    pub f: AnalysisFuncRef,
    pub local: VarSet,
    pub transient: HashMap<u64, u64>,
    pub blocks: Vec<Block>,
    pub defs: Vec<DefRef>,
    pub defs_of: OrderedMap<u64, Vec<DefRef>>,
    pub events: OrderedMap<u64, Vec<Event>>,
    pub capture_live_in: Option<HashMap<u64, VarMap>>,
    _idcache: HashMap<u128, Vec<DefRef>>,
    pub _upd: Option<UpdCache>,
    _scl: HashMap<u64, Vec<Node>>,
    _tcl: HashMap<u64, Vec<Node>>,
    _pcaps: HashMap<Option<Key>, Vec<Var>>,
    _anycap: bool,
    pub reach: OrderedMap<u64, (Node, Vec<DefRef>)>,
    pub capreach: Vec<(Var, CapKey, Vec<DefRef>)>,
    pub ver: HashMap<u64, Option<Version>>,
    pub watch: HashMap<u64, HashMap<u64, Option<Version>>>,
}

impl Analysis {
    pub fn new(
        f: AnalysisFuncRef,
        local_vars: VarSet,
        transient: Option<HashMap<u64, u64>>,
    ) -> Analysis {
        let blocks = f.borrow_mut().cfg.compute_preds();
        let anycap = {
            let fb = f.borrow();
            let mut any = false;
            for (_k, caps) in fb.closure_captures.iter() {
                for v in caps {
                    if local_vars.contains(&var_id(v)) {
                        any = true;
                        break;
                    }
                }
                if any {
                    break;
                }
            }
            !fb.closure_captures.is_empty() && any
        };
        Analysis {
            f,
            local: local_vars,
            transient: transient.unwrap_or_default(),
            blocks,
            defs: Vec::new(),
            defs_of: OrderedMap::new(),
            events: OrderedMap::new(),
            capture_live_in: None,
            _idcache: HashMap::new(),
            _upd: None,
            _scl: HashMap::new(),
            _tcl: HashMap::new(),
            _pcaps: HashMap::new(),
            _anycap: anycap,
            reach: OrderedMap::new(),
            capreach: Vec::new(),
            ver: HashMap::new(),
            watch: HashMap::new(),
        }
    }

    fn _stat_closures(&mut self, s: &Node, es: Option<&[Node]>) -> Vec<Node> {
        if !self._anycap {
            return Vec::new();
        }
        if let Some(r) = self._scl.get(&s.id) {
            return r.clone();
        }
        let mut r: Vec<Node> = Vec::new();
        match es {
            Some(list) => {
                for e in list {
                    closures_in(e, &mut r);
                }
            }
            None => {
                for e in stat_exprs(s) {
                    closures_in(&e, &mut r);
                }
            }
        }
        self._scl.insert(s.id, r.clone());
        r
    }

    fn _term_closures(&mut self, b: &Block, te: Option<&[Node]>) -> Vec<Node> {
        if !self._anycap {
            return Vec::new();
        }
        let bid = b.borrow().id;
        if let Some(r) = self._tcl.get(&bid) {
            return r.clone();
        }
        let mut r: Vec<Node> = Vec::new();
        match te {
            Some(list) => {
                for e in list {
                    closures_in(e, &mut r);
                }
            }
            None => {
                for e in term_exprs(b) {
                    closures_in(&e, &mut r);
                }
            }
        }
        self._tcl.insert(bid, r.clone());
        r
    }

    fn _caps(&mut self, proto: Option<Key>) -> Vec<Var> {
        if let Some(r) = self._pcaps.get(&proto) {
            return r.clone();
        }
        let caps = match &proto {
            Some(k) => self
                .f
                .borrow()
                .closure_captures
                .get(k)
                .cloned()
                .unwrap_or_default(),
            None => Vec::new(),
        };
        let local = &self.local;
        let mut r: Vec<Var> = Vec::new();
        for v in caps {
            let vid = var_id(&v);
            if local.contains(&vid) && !r.iter().any(|x| var_id(x) == vid) {
                r.push(v);
            }
        }
        self._pcaps.insert(proto, r.clone());
        r
    }

    pub fn compute_capture_live(&mut self) {
        let captured = !self.f.borrow().captured.is_empty();
        if !captured {
            return;
        }
        let bl = self.blocks.clone();
        let mut cin: HashMap<u64, VarMap> = HashMap::new();
        let mut cout: HashMap<u64, VarMap> = HashMap::new();
        for b in &bl {
            let bid = b.borrow().id;
            cin.insert(bid, VarMap::new());
            cout.insert(bid, VarMap::new());
        }
        loop {
            let mut changed = false;
            for b in &bl {
                let bid = b.borrow().id;
                let mut cur: VarMap = VarMap::new();
                let preds = b.borrow().preds.clone();
                for p in &preds {
                    let pid = p.borrow().id;
                    if let Some(co) = cout.get(&pid) {
                        for (k, v) in co {
                            cur.insert(*k, v.clone());
                        }
                    }
                }
                cin.insert(bid, cur.clone());
                let o = self._cap_out(b, &cur);
                let same = match cout.get(&bid) {
                    Some(old) => varset_eq(old, &o),
                    None => false,
                };
                if !same {
                    cout.insert(bid, o);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        self.capture_live_in = Some(cin);
    }

    fn _cap_out(&mut self, b: &Block, cin: &VarMap) -> VarMap {
        let mut cur: VarMap = cin.clone();
        let mut pending: HashMap<u64, HashSet<u64>> = HashMap::new();
        let stats = b.borrow().stats.clone();
        for s in &stats {
            if let Kind::Close { var } = &*s.k() {
                if let Some(v) = node_var(var) {
                    cur.remove(&var_id(&v));
                }
                continue;
            }
            self._capture(s, &mut cur, &mut pending);
            if let Some(rm) = pending.remove(&s.id) {
                for vid in rm {
                    cur.remove(&vid);
                }
            }
        }
        for c in self._term_closures(b, None) {
            let proto = closure_proto(&c);
            for v in self._caps(proto) {
                cur.insert(var_id(&v), v);
            }
        }
        cur
    }

    fn _capture(&mut self, s: &Node, cur: &mut VarMap, pending: &mut HashMap<u64, HashSet<u64>>) {
        let cl = self._stat_closures(s, None);
        if cl.is_empty() {
            return;
        }
        let tr = self.transient.get(&s.id).copied();
        for c in &cl {
            let proto = closure_proto(c);
            let caps = self._caps(proto);
            match tr {
                Some(tr) => {
                    let e = pending.entry(tr).or_default();
                    for v in &caps {
                        let vid = var_id(v);
                        if !cur.contains_key(&vid) {
                            e.insert(vid);
                        }
                    }
                }
                None => {
                    for p in pending.values_mut() {
                        for v in &caps {
                            p.remove(&var_id(v));
                        }
                    }
                }
            }
            for v in caps {
                cur.insert(var_id(&v), v);
            }
        }
    }

    pub fn build(&mut self) -> &mut Self {
        self.compute_capture_live();
        let blocks = self.blocks.clone();
        let (entry, entry_defs) = {
            let fb = self.f.borrow();
            (fb.cfg.entry.clone(), fb.entry_defs.clone())
        };
        for b in blocks {
            let bid = b.borrow().id;
            let mut ev: Vec<Event> = Vec::new();
            let mut cur: VarMap = match &self.capture_live_in {
                Some(cin) => cin.get(&bid).cloned().unwrap_or_default(),
                None => VarMap::new(),
            };
            if Rc::ptr_eq(&b, &entry) {
                for v in &entry_defs {
                    let d = self._newdef(v, DefKind::Entry, &b, -1, None);
                    ev.push(Event::Def(d));
                }
            }
            let mut pending: HashMap<u64, HashSet<u64>> = HashMap::new();
            let stats = b.borrow().stats.clone();
            for (i, s) in stats.iter().enumerate() {
                let i = i as i64;
                let es = stat_exprs(s);
                for e in &es {
                    let mut ns: Vec<Node> = Vec::new();
                    expr_vars(e, &mut ns);
                    for n in &ns {
                        if matches!(&*n.k(), Kind::Name { .. } | Kind::MultiRef { .. }) {
                            if let Some(v) = node_var(n) {
                                if self.local.contains(&var_id(&v)) {
                                    ev.push(Event::Use(n.clone()));
                                }
                            }
                        }
                    }
                }
                if let Kind::Close { var } = &*s.k() {
                    if let Some(v) = node_var(var) {
                        if self.local.contains(&var_id(&v)) {
                            ev.push(Event::Use(var.clone()));
                            let d = self._newdef(&v, DefKind::Kill, &b, i, Some(s));
                            ev.push(Event::Def(d));
                        }
                        cur.remove(&var_id(&v));
                    }
                    continue;
                }
                let live_before: VarMap = cur.clone();
                let defs_here: Vec<Var> = stat_defs(s)
                    .into_iter()
                    .filter(|v| self.local.contains(&var_id(v)))
                    .collect();
                let mut deferred: Vec<Event> = Vec::new();
                let scl = self._stat_closures(s, Some(&es));
                for c in &scl {
                    let proto = closure_proto(c);
                    let key = proto_key(&proto);
                    for v in self._caps(proto) {
                        if defs_here.iter().any(|x| var_id(x) == var_id(&v)) {
                            deferred.push(Event::CapUse(v, key.clone()));
                        } else {
                            ev.push(Event::CapUse(v, key.clone()));
                        }
                    }
                }
                self._capture(s, &mut cur, &mut pending);
                let calls = matches!(&*s.k(), Kind::SetListMulti { .. }) || es.iter().any(has_call);
                if calls && !cur.is_empty() {
                    let mut ids: Vec<u64> = cur.keys().copied().collect();
                    ids.sort_unstable();
                    for vid in ids {
                        let v = cur.get(&vid).unwrap().clone();
                        ev.push(Event::CapUse(v.clone(), CapKey::None));
                        let d = self._newdef(&v, DefKind::MayDef, &b, i, Some(s));
                        ev.push(Event::Def(d));
                    }
                }
                for v in &defs_here {
                    let d = self._newdef(v, DefKind::Def, &b, i, Some(s));
                    if live_before.contains_key(&var_id(v)) {
                        ev.push(Event::CapUse(
                            v.clone(),
                            CapKey::Chain(Chain { d: d.clone() }),
                        ));
                    }
                    ev.push(Event::Def(d));
                }
                ev.extend(deferred);
                if let Some(rm) = pending.remove(&s.id) {
                    for vid in rm {
                        cur.remove(&vid);
                    }
                }
            }
            let te = term_exprs(&b);
            let tcl = self._term_closures(&b, Some(&te));
            for c in &tcl {
                let proto = closure_proto(c);
                let key = proto_key(&proto);
                for v in self._caps(proto) {
                    ev.push(Event::CapUse(v.clone(), key.clone()));
                    cur.insert(var_id(&v), v);
                }
            }
            let tag = term_kind(&b);
            let term_has_call = te.iter().any(has_call);
            if !cur.is_empty() && tag == "cond" && term_has_call {
                let mut ids: Vec<u64> = cur.keys().copied().collect();
                ids.sort_unstable();
                for vid in ids {
                    let v = cur.get(&vid).unwrap().clone();
                    ev.push(Event::CapUse(v.clone(), CapKey::None));
                    let d = self._newdef(&v, DefKind::MayDef, &b, stats.len() as i64, None);
                    ev.push(Event::Def(d));
                }
            }
            for e in &te {
                let mut ns: Vec<Node> = Vec::new();
                expr_vars(e, &mut ns);
                for n in &ns {
                    if matches!(&*n.k(), Kind::Name { .. } | Kind::MultiRef { .. }) {
                        if let Some(v) = node_var(n) {
                            if self.local.contains(&var_id(&v)) {
                                ev.push(Event::Use(n.clone()));
                            }
                        }
                    }
                }
            }
            for v in term_defs(&b) {
                if self.local.contains(&var_id(&v)) {
                    let d = self._newdef(&v, DefKind::Def, &b, stats.len() as i64, None);
                    if cur.contains_key(&var_id(&v)) {
                        ev.push(Event::CapUse(
                            v.clone(),
                            CapKey::Chain(Chain { d: d.clone() }),
                        ));
                    }
                    ev.push(Event::Def(d));
                }
            }
            if !cur.is_empty()
                && ((tag == "cond" && term_has_call) || tag == "ret" || tag == "exit")
            {
                let mut ids: Vec<u64> = cur.keys().copied().collect();
                ids.sort_unstable();
                for vid in ids {
                    let v = cur.get(&vid).unwrap().clone();
                    ev.push(Event::CapUse(v.clone(), CapKey::None));
                }
            }
            self.events.insert(bid, ev);
        }
        self.solve();
        self
    }

    fn _newdef(&mut self, v: &Var, kind: DefKind, b: &Block, i: i64, s: Option<&Node>) -> DefRef {
        let d = Rc::new(DefSite {
            id: self.defs.len() as i64,
            var: Some(v.clone()),
            kind,
            block: Some(b.clone()),
            index: i,
            stat: s.cloned(),
        });
        self.defs.push(d.clone());
        let vid = var_id(v);
        match self.defs_of.get_mut(&vid) {
            Some(list) => list.push(d.clone()),
            None => {
                self.defs_of.insert(vid, vec![d.clone()]);
            }
        }
        d
    }

    pub fn solve(&mut self) {
        crate::ir::ssa::solve_ssa(self);
    }

    pub fn version_at(&self, node_id: u64) -> Option<&Version> {
        match self.ver.get(&node_id) {
            Some(Some(v)) => Some(v),
            _ => None,
        }
    }
}

// prostone @ leakd.fr

fn term_kind(b: &Block) -> &'static str {
    match &b.borrow().term {
        Some(Term::Cond(..)) => "cond",
        Some(Term::Ret(_)) => "ret",
        Some(Term::Exit) => "exit",
        Some(Term::Jump(_)) => "jump",
        Some(Term::ForIn(..)) => "forin",
        Some(Term::ForNum(..)) => "fornum",
        None => "none",
    }
}

pub fn local_vars_of(f: &AnalysisFunc) -> VarSet {
    let mut out: VarSet = f.params.iter().map(|v| var_id(v)).collect();
    for b in f.cfg.blocks() {
        for v in term_defs(&b) {
            out.insert(var_id(&v));
        }
        for s in b.borrow().stats.iter() {
            for v in stat_defs(s) {
                out.insert(var_id(&v));
            }
            if let Kind::Close { var } = &*s.k() {
                if let Some(v) = node_var(var) {
                    if crate::ir::var::is_ir(&v) {
                        out.insert(var_id(&v));
                    }
                }
            }
        }
    }
    for v in &f.extern_vars {
        out.remove(v);
    }
    out
}

struct WebVars {
    uf: UF,
    index: HashMap<i64, usize>,
    vars: Vec<Var>,
    captured_roots: HashSet<i64>,
}

impl WebVars {
    fn var_for(&mut self, d: &DefRef) -> Var {
        let r = self.uf.find(d.id);
        if let Some(&i) = self.index.get(&r) {
            return self.vars[i].clone();
        }
        let base = d.var().clone();
        let kind = if d.kind == DefKind::Entry {
            "param"
        } else {
            "local"
        };
        let w = mkvar(&var_name(&base), kind);
        {
            let mut wd = w.borrow_mut();
            wd.info = Some(Box::new(VarInfo {
                orig: Some(base),
                captured: self.captured_roots.contains(&r),
                ..Default::default()
            }));
        }
        self.index.insert(r, self.vars.len());
        self.vars.push(w.clone());
        w
    }
}

fn not_kill_maydef(d: &DefRef) -> bool {
    !matches!(d.kind, DefKind::Kill | DefKind::MayDef)
}

pub fn split_webs(f: AnalysisFuncRef) -> Analysis {
    let (local, transient) = {
        let fb = f.borrow();
        let local = local_vars_of(&fb);
        let transient = transient_closures(&fb, &local);
        (local, transient)
    };
    let mut an = Analysis::new(f.clone(), local, Some(transient));
    an.build();
    let mut closes: HashMap<u64, Node> = HashMap::new();
    {
        let blocks = f.borrow().cfg.blocks();
        for b in blocks {
            let stats = b.borrow().stats.clone();
            for s in &stats {
                if let Kind::Close { var } = &*s.k() {
                    closes.insert(var.id, s.clone());
                }
            }
        }
    }
    let mut wv = WebVars {
        uf: UF::new(),
        index: HashMap::new(),
        vars: Vec::new(),
        captured_roots: HashSet::new(),
    };
    for d in &an.defs {
        wv.uf.find(d.id);
    }
    for (nid, (_node, ds)) in an.reach.iter() {
        if closes.contains_key(nid) {
            continue;
        }
        let ds: Vec<DefRef> = ds.iter().filter(|d| not_kill_maydef(d)).cloned().collect();
        if ds.len() < 2 {
            continue;
        }
        for d in ds.iter().skip(1) {
            wv.uf.union(ds[0].id, d.id);
        }
    }
    for (_v, key, ds) in &an.capreach {
        let mut ds: Vec<DefRef> = ds.iter().filter(|d| not_kill_maydef(d)).cloned().collect();
        if let CapKey::Chain(c) = key {
            ds.push(c.d.clone());
        }
        if ds.len() < 2 {
            continue;
        }
        for d in ds.iter().skip(1) {
            wv.uf.union(ds[0].id, d.id);
        }
    }
    for (_v, key, ds) in &an.capreach {
        if let CapKey::Chain(c) = key {
            let r = wv.uf.find(c.d.id);
            wv.captured_roots.insert(r);
        }
        for d in ds {
            if not_kill_maydef(d) {
                let r = wv.uf.find(d.id);
                wv.captured_roots.insert(r);
            }
        }
    }
    let params: Vec<Var> = an
        .defs
        .iter()
        .filter(|d| d.kind == DefKind::Entry)
        .map(|d| wv.var_for(d))
        .collect();
    {
        let mut fb = f.borrow_mut();
        fb.params = params.clone();
        fb.entry_defs = params.clone();
    }
    let mut extra_closes: HashMap<u64, Vec<Var>> = HashMap::new();
    for (nid, (node, ds)) in an.reach.iter() {
        let ds: Vec<DefRef> = ds.iter().filter(|d| not_kill_maydef(d)).cloned().collect();
        if ds.is_empty() {
            if !matches!(&*node.k(), Kind::Name { .. }) || closes.contains_key(nid) {
                continue;
            }
            if let Kind::Name { var, name } = &mut *node.km() {
                *var = None;
                *name = Box::from("__NIL__");
            }
            continue;
        }
        let w = wv.var_for(&ds[0]);
        match &mut *node.km() {
            Kind::Name { var, name } => {
                *var = Some(w.clone());
                *name = var_name(&w).into();
            }
            Kind::MultiRef { var } => {
                *var = w.clone();
            }
            Kind::SelectN { var, .. } => {
                *var = w.clone();
            }
            _ => {}
        }
        if closes.contains_key(nid) {
            let mut more: Vec<Var> = Vec::new();
            for d in ds.iter().skip(1) {
                let x = wv.var_for(d);
                if !Rc::ptr_eq(&x, &w) && !more.iter().any(|m| Rc::ptr_eq(m, &x)) {
                    more.push(x);
                }
            }
            if !more.is_empty() {
                if let Some(c) = closes.get(nid) {
                    extra_closes.insert(c.id, more);
                }
            }
        }
    }
    if !extra_closes.is_empty() {
        let blocks = f.borrow().cfg.blocks();
        for b in blocks {
            let stats = b.borrow().stats.clone();
            if !stats.iter().any(|s| extra_closes.contains_key(&s.id)) {
                continue;
            }
            let mut out: Vec<Node> = Vec::new();
            for s in &stats {
                out.push(s.clone());
                if let Some(more) = extra_closes.get(&s.id) {
                    for x in more {
                        out.push(ast::Close(crate::ir::var::v(x)));
                    }
                }
            }
            b.borrow_mut().stats = out;
        }
    }
    for d in &an.defs {
        if d.kind != DefKind::Def {
            continue;
        }
        let w = wv.var_for(d);
        let s = match &d.stat {
            Some(s) => s.clone(),
            None => continue,
        };
        let mut k = s.km();
        match &mut *k {
            Kind::Assign { targets, .. } => {
                for tg in Rc::make_mut(targets).iter_mut() {
                    if let Kind::Name { var, name } = &mut *tg.km() {
                        if let Some(tv) = var {
                            if var_id(tv) == var_id(d.var()) {
                                *var = Some(w.clone());
                                *name = var_name(&w).into();
                            }
                        }
                    }
                }
            }
            Kind::MultiAssign { var, .. } => {
                *var = w.clone();
            }
            _ => {}
        }
    }
    {
        let mut fb = f.borrow_mut();
        for (v, key, ds) in &an.capreach {
            let k = match key {
                CapKey::Proto(k) => k.clone(),
                _ => continue,
            };
            let ds: Vec<DefRef> = ds.iter().filter(|d| not_kill_maydef(d)).cloned().collect();
            if let Some(d0) = ds.first() {
                let w = wv.var_for(d0);
                fb.closure_web.insert((k, var_id(v)), w);
            }
        }
        fb.webvars = wv.vars.clone();
    }
    let mut rw = |e: &Node| -> Option<Node> {
        if let Kind::Name { name, var: None } = &*e.k() {
            if &**name == "__NIL__" {
                return Some(ast::Nil());
            }
        }
        None
    };
    let blocks = f.borrow().cfg.blocks();
    for b in blocks {
        let stats = b.borrow().stats.clone();
        rewrite_block(&stats, &mut rw);
        let term = b.borrow().term.clone();
        if let Some(t) = term {
            b.borrow_mut().term = Some(rewrite_term(&t, &mut rw));
        }
    }
    an
}

// By LeakD - leakd.fr
