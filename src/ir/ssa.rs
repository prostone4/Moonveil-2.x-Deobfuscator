// by prostone

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::ir::cfg::Block;
use crate::ir::dataflow::{
    defset_is_subset, defset_singleton, defset_union, maydef, Analysis, CapKey, DefKind, DefRef,
    DefSet, Event, OrderedMap, MAYDEF_ID,
};
use crate::ir::var::{var_id, Var};
use crate::syntax::ast::Kind;

#[derive(Clone)]
pub enum Version {
    Def(DefRef),
    Phi(Rc<Phi>),
    May(Rc<MayVer>),
    Kill(Rc<KillVer>),
}

pub struct Phi {
    pub var: Var,
    pub block: Block,
    pub ops: RefCell<Vec<Option<Version>>>,
    pub defs: RefCell<DefSet>,
}

pub struct MayVer {
    pub site: DefRef,
    pub prev: Option<Version>,
    pub defs: RefCell<DefSet>,
}

pub struct KillVer {
    pub prev: Option<Version>,
}

impl Version {
    pub fn prev(&self) -> Option<Version> {
        match self {
            Version::May(m) => m.prev.clone(),
            Version::Kill(k) => k.prev.clone(),
            _ => None,
        }
    }
}

fn version_ptr(v: &Version) -> usize {
    match v {
        Version::Def(r) => Rc::as_ptr(r) as *const () as usize,
        Version::Phi(r) => Rc::as_ptr(r) as *const () as usize,
        Version::May(r) => Rc::as_ptr(r) as *const () as usize,
        Version::Kill(r) => Rc::as_ptr(r) as *const () as usize,
    }
}

pub fn same_version(a: &Option<Version>, b: &Option<Version>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => version_ptr(x) == version_ptr(y),
        _ => false,
    }
}

pub(crate) fn resolve_defs(x: &Option<Version>, cache: &mut HashMap<usize, DefSet>) -> DefSet {
    let mut cur = x.clone();
    let mut path: Vec<Version> = Vec::new();
    let result: DefSet = loop {
        match &cur {
            None => break DefSet::new(),
            Some(Version::Phi(ph)) => break ph.defs.borrow().clone(),
            Some(Version::Def(d)) => break defset_singleton(d),
            Some(v) => {
                let key = version_ptr(v);
                if let Some(r) = cache.get(&key) {
                    break r.clone();
                }
                let next = v.prev();
                path.push(v.clone());
                cur = next;
            }
        }
    };
    let mut result = result;
    for y in path.iter().rev() {
        if matches!(y, Version::May(_)) && !result.contains_key(&MAYDEF_ID) {
            result.insert(MAYDEF_ID, maydef());
        }
        cache.insert(version_ptr(y), result.clone());
    }
    result
}

pub fn dominators(_blocks: &[Block], entry: &Block) -> (Vec<Block>, HashMap<u64, Block>) {
    let mut order: Vec<Block> = Vec::new();
    let mut seen: HashSet<u64> = HashSet::new();
    seen.insert(entry.borrow().id);
    let mut stack: Vec<(Block, usize, Vec<Block>)> = Vec::new();
    {
        let succs = entry.borrow().succs();
        stack.push((entry.clone(), 0, succs));
    }
    while let Some((b, mut i, succs)) = stack.pop() {
        let mut nxt: Option<(Block, usize)> = None;
        while i < succs.len() {
            let cand = succs[i].clone();
            i += 1;
            if !seen.contains(&cand.borrow().id) {
                nxt = Some((cand, i));
                break;
            }
        }
        match nxt {
            Some((cand, next_i)) => {
                seen.insert(cand.borrow().id);
                let cs = cand.borrow().succs();
                stack.push((b, next_i, succs));
                stack.push((cand, 0, cs));
            }
            None => order.push(b),
        }
    }
    order.reverse();
    let idx: HashMap<u64, usize> = order
        .iter()
        .enumerate()
        .map(|(i, b)| (b.borrow().id, i))
        .collect();
    let mut idom: HashMap<u64, Block> = HashMap::new();
    idom.insert(entry.borrow().id, entry.clone());
    let mut changed = true;
    while changed {
        changed = false;
        for b in order.iter().skip(1) {
            let bid = b.borrow().id;
            let mut new: Option<Block> = None;
            for p in &b.borrow().preds {
                if !idom.contains_key(&p.borrow().id) {
                    continue;
                }
                match &new {
                    None => new = Some(p.clone()),
                    Some(cur_new) => {
                        let mut a = p.clone();
                        let mut c = cur_new.clone();
                        while !Rc::ptr_eq(&a, &c) {
                            let aid = a.borrow().id;
                            let cid = c.borrow().id;
                            if idx[&aid] > idx[&cid] {
                                a = idom[&aid].clone();
                            } else if idx[&cid] > idx[&aid] {
                                c = idom[&cid].clone();
                            }
                        }
                        new = Some(a);
                    }
                }
            }
            if let Some(n) = new {
                let same = idom.get(&bid).map(|x| Rc::ptr_eq(x, &n)).unwrap_or(false);
                if !same {
                    idom.insert(bid, n);
                    changed = true;
                }
            }
        }
    }
    (order, idom)
}

enum Op {
    Set(DefSet),
    Phi(Rc<Phi>),
    May(Rc<MayVer>),
}

fn stack_top(stacks: &HashMap<u64, Vec<Version>>, v: u64) -> Option<Version> {
    stacks.get(&v).and_then(|s| s.last().cloned())
}

pub fn solve_ssa(an: &mut Analysis) {
    let blocks = an.blocks.clone();
    let entry = an.f.borrow().cfg.entry.clone();
    let (order, idom) = dominators(&blocks, &entry);
    let byid: HashMap<u64, Block> = order.iter().map(|b| (b.borrow().id, b.clone())).collect();
    let mut children: HashMap<u64, Vec<Block>> =
        order.iter().map(|b| (b.borrow().id, Vec::new())).collect();
    for b in &order {
        let bid = b.borrow().id;
        if !Rc::ptr_eq(b, &entry) {
            if let Some(p) = idom.get(&bid) {
                if !Rc::ptr_eq(p, b) {
                    let pid = p.borrow().id;
                    children.get_mut(&pid).unwrap().push(b.clone());
                }
            }
        }
    }
    let mut df: HashMap<u64, BTreeSet<u64>> = order
        .iter()
        .map(|b| (b.borrow().id, BTreeSet::new()))
        .collect();
    for b in &order {
        let bid = b.borrow().id;
        let preds: Vec<Block> = b
            .borrow()
            .preds
            .iter()
            .filter(|p| byid.contains_key(&p.borrow().id))
            .cloned()
            .collect();
        if preds.len() >= 2 {
            for p in preds {
                let mut r: Option<Block> = Some(p);
                loop {
                    let rr = match &r {
                        Some(x) => x.clone(),
                        None => break,
                    };
                    let stop = match idom.get(&bid) {
                        Some(d) => Rc::ptr_eq(&rr, d),
                        None => false,
                    };
                    if stop {
                        break;
                    }
                    let rid = rr.borrow().id;
                    df.get_mut(&rid).unwrap().insert(bid);
                    if Rc::ptr_eq(&rr, &entry) {
                        break;
                    }
                    r = idom.get(&rid).cloned();
                }
            }
        }
    }
    let mut defblocks: Vec<(Var, BTreeSet<u64>)> = Vec::new();
    let mut db_index: HashMap<u64, usize> = HashMap::new();
    for b in &order {
        let bid = b.borrow().id;
        if let Some(evs) = an.events.get(&bid) {
            for ev in evs {
                if let Event::Def(x) = ev {
                    let v = x.var.clone().unwrap();
                    let vid = var_id(&v);
                    match db_index.get(&vid) {
                        Some(&i) => {
                            defblocks[i].1.insert(bid);
                        }
                        None => {
                            db_index.insert(vid, defblocks.len());
                            defblocks.push((v, BTreeSet::from([bid])));
                        }
                    }
                }
            }
        }
    }
    let cand: HashSet<u64> = defblocks
        .iter()
        .filter(|(_, dbs)| {
            dbs.iter()
                .any(|x| df.get(x).map(|s| !s.is_empty()).unwrap_or(false))
        })
        .map(|(v, _)| var_id(v))
        .collect();
    let mut ue: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut kill: HashMap<u64, HashSet<u64>> = HashMap::new();
    for b in &order {
        let bid = b.borrow().id;
        let mut u: HashSet<u64> = HashSet::new();
        let mut d: HashSet<u64> = HashSet::new();
        if let Some(evs) = an.events.get(&bid) {
            for ev in evs {
                match ev {
                    Event::Def(x) => {
                        let vid = var_id(x.var.as_ref().unwrap());
                        if !cand.contains(&vid) {
                            continue;
                        }
                        if matches!(x.kind, DefKind::MayDef | DefKind::Kill) && !d.contains(&vid) {
                            u.insert(vid);
                        }
                        d.insert(vid);
                    }
                    Event::Use(x) => {
                        if let Some(v) = crate::ir::dataflow::node_var(x) {
                            let vid = var_id(&v);
                            if cand.contains(&vid) && !d.contains(&vid) {
                                u.insert(vid);
                            }
                        }
                    }
                    Event::CapUse(v, _) => {
                        let vid = var_id(v);
                        if cand.contains(&vid) && !d.contains(&vid) {
                            u.insert(vid);
                        }
                    }
                }
            }
        }
        ue.insert(bid, u);
        kill.insert(bid, d);
    }
    let mut live_in: HashMap<u64, HashSet<u64>> = order
        .iter()
        .map(|b| {
            let id = b.borrow().id;
            (id, ue.get(&id).cloned().unwrap_or_default())
        })
        .collect();
    loop {
        let mut changed = false;
        for b in order.iter().rev() {
            let bid = b.borrow().id;
            let mut out: HashSet<u64> = HashSet::new();
            for s in b.borrow().succs() {
                let sid = s.borrow().id;
                if let Some(li) = live_in.get(&sid) {
                    out.extend(li.iter().copied());
                }
            }
            let mut inn = ue.get(&bid).cloned().unwrap_or_default();
            for v in out {
                if !kill.get(&bid).map(|k| k.contains(&v)).unwrap_or(false) {
                    inn.insert(v);
                }
            }
            if inn.len() != live_in.get(&bid).map(|s| s.len()).unwrap_or(0) {
                live_in.insert(bid, inn);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut phis: HashMap<u64, OrderedMap<u64, Rc<Phi>>> = order
        .iter()
        .map(|b| (b.borrow().id, OrderedMap::new()))
        .collect();
    for (v, dbs) in &defblocks {
        let vid = var_id(v);
        let mut work: Vec<u64> = dbs.iter().copied().collect();
        let mut has: HashSet<u64> = HashSet::new();
        while let Some(bid) = work.pop() {
            let dfb = df.get(&bid).cloned().unwrap_or_default();
            for y in dfb {
                if has.contains(&y) {
                    continue;
                }
                if !live_in.get(&y).map(|s| s.contains(&vid)).unwrap_or(false) {
                    continue;
                }
                has.insert(y);
                let ph = Rc::new(Phi {
                    var: v.clone(),
                    block: byid.get(&y).unwrap().clone(),
                    ops: RefCell::new(Vec::new()),
                    defs: RefCell::new(DefSet::new()),
                });
                if let Some(m) = phis.get_mut(&y) {
                    m.insert(vid, ph);
                }
                if !dbs.contains(&y) {
                    work.push(y);
                }
            }
        }
    }
    let mut watch_src: HashMap<u64, HashSet<u64>> = HashMap::new();
    for (vid, ds) in an.defs_of.iter() {
        for d in ds {
            if d.kind != DefKind::Def {
                continue;
            }
            let s = match &d.stat {
                Some(s) => s,
                None => continue,
            };
            let sk = s.k();
            let (targets, exprs) = match &*sk {
                Kind::Assign { targets, exprs } => (targets, exprs),
                _ => continue,
            };
            if targets.len() != exprs.len() {
                continue;
            }
            for (tg, e) in targets.iter().zip(exprs.iter()) {
                let tv = match &*tg.k() {
                    Kind::Name { var: Some(tv), .. } => tv.clone(),
                    _ => continue,
                };
                let ev = match &*e.k() {
                    Kind::Name { var: Some(ev), .. } => ev.clone(),
                    _ => continue,
                };
                if var_id(&tv) == *vid {
                    watch_src.entry(*vid).or_default().insert(var_id(&ev));
                }
            }
        }
    }
    let mut ver: HashMap<u64, Option<Version>> = HashMap::new();
    let mut watch: HashMap<u64, HashMap<u64, Option<Version>>> = HashMap::new();
    let mut capver: Vec<(Var, CapKey, Option<Version>)> = Vec::new();
    let mut stacks: HashMap<u64, Vec<Version>> = HashMap::new();
    let mut pushed: HashMap<u64, Vec<u64>> = HashMap::new();
    let mut walk: Vec<(Block, u8)> = vec![(entry.clone(), 0)];
    while let Some((b, state)) = walk.pop() {
        let bid = b.borrow().id;
        if state == 0 {
            let mut plist: Vec<u64> = Vec::new();
            if let Some(ps) = phis.get(&bid) {
                for (v, ph) in ps.iter() {
                    stacks.entry(*v).or_default().push(Version::Phi(ph.clone()));
                    plist.push(*v);
                }
            }
            if let Some(evs) = an.events.get(&bid) {
                for ev in evs {
                    match ev {
                        Event::Use(x) => {
                            let v = match crate::ir::dataflow::node_var(x) {
                                Some(v) => v,
                                None => continue,
                            };
                            let vid = var_id(&v);
                            ver.insert(x.id, stack_top(&stacks, vid));
                            if let Some(srcs) = watch_src.get(&vid) {
                                let mut w: HashMap<u64, Option<Version>> = HashMap::new();
                                for y in srcs {
                                    w.insert(*y, stack_top(&stacks, *y));
                                }
                                watch.insert(x.id, w);
                            }
                        }
                        Event::Def(x) => {
                            let v = x.var.clone().unwrap();
                            let vid = var_id(&v);
                            let prev = stack_top(&stacks, vid);
                            let nv = match x.kind {
                                DefKind::MayDef => Version::May(Rc::new(MayVer {
                                    site: x.clone(),
                                    prev,
                                    defs: RefCell::new(DefSet::new()),
                                })),
                                DefKind::Kill => Version::Kill(Rc::new(KillVer { prev })),
                                _ => Version::Def(x.clone()),
                            };
                            stacks.entry(vid).or_default().push(nv);
                            plist.push(vid);
                        }
                        Event::CapUse(v, key) => {
                            let vid = var_id(v);
                            capver.push((v.clone(), key.clone(), stack_top(&stacks, vid)));
                        }
                    }
                }
            }
            for s in b.borrow().succs() {
                let sid = s.borrow().id;
                if let Some(ps) = phis.get(&sid) {
                    for (v, ph) in ps.iter() {
                        ph.ops.borrow_mut().push(stack_top(&stacks, *v));
                    }
                }
            }
            pushed.insert(bid, plist);
            walk.push((b.clone(), 1));
            if let Some(ch) = children.get(&bid) {
                for c in ch.iter().rev() {
                    walk.push((c.clone(), 0));
                }
            }
        } else if let Some(list) = pushed.remove(&bid) {
            for v in list {
                if let Some(st) = stacks.get_mut(&v) {
                    st.pop();
                }
            }
        }
    }
    let mut allphis: Vec<Rc<Phi>> = Vec::new();
    for b in &order {
        let bid = b.borrow().id;
        if let Some(m) = phis.get(&bid) {
            for ph in m.values() {
                allphis.push(ph.clone());
            }
        }
    }
    let mut cache_may: HashMap<usize, DefSet> = HashMap::new();
    let mut pops: Vec<(Rc<Phi>, Vec<Op>)> = Vec::new();
    for ph in &allphis {
        let mut ops: Vec<Op> = Vec::new();
        for op in ph.ops.borrow().iter() {
            match op {
                Some(Version::Kill(_)) => {}
                Some(Version::Phi(p)) => ops.push(Op::Phi(p.clone())),
                Some(Version::May(m)) => ops.push(Op::May(m.clone())),
                Some(Version::Def(d)) => ops.push(Op::Set(defset_singleton(d))),
                None => ops.push(Op::Set(DefSet::new())),
            }
        }
        pops.push((ph.clone(), ops));
    }
    let mut changed = true;
    while changed {
        changed = false;
        cache_may.clear();
        for (ph, ops) in &pops {
            let mut acc = ph.defs.borrow().clone();
            for op in ops {
                let d: DefSet = match op {
                    Op::Set(s) => s.clone(),
                    Op::Phi(p) => p.defs.borrow().clone(),
                    Op::May(m) => resolve_defs(&Some(Version::May(m.clone())), &mut cache_may),
                };
                if !defset_is_subset(&d, &acc) {
                    defset_union(&mut acc, &d);
                }
            }
            let same = {
                let cur = ph.defs.borrow();
                crate::ir::dataflow::defset_eq(&acc, &cur)
            };
            if !same {
                *ph.defs.borrow_mut() = acc;
                changed = true;
            }
        }
    }
    cache_may.clear();
    let mut reach: OrderedMap<u64, (crate::syntax::ast::Node, Vec<DefRef>)> = OrderedMap::new();
    for b in &order {
        let bid = b.borrow().id;
        if let Some(evs) = an.events.get(&bid) {
            for ev in evs {
                if let Event::Use(x) = ev {
                    let v = match ver.get(&x.id) {
                        Some(v) => v.clone(),
                        None => None,
                    };
                    let lst: Vec<DefRef> = match &v {
                        None => Vec::new(),
                        Some(Version::Def(d)) => vec![d.clone()],
                        Some(Version::Phi(p)) => p.defs.borrow().values().cloned().collect(),
                        Some(other) => resolve_defs(&Some(other.clone()), &mut cache_may)
                            .into_values()
                            .collect(),
                    };
                    reach.insert(x.id, (x.clone(), lst));
                }
            }
        }
    }
    let capreach: Vec<(Var, CapKey, Vec<DefRef>)> = capver
        .iter()
        .map(|(v, key, vv)| {
            (
                v.clone(),
                key.clone(),
                resolve_defs(vv, &mut cache_may).into_values().collect(),
            )
        })
        .collect();
    an.reach = reach;
    an.capreach = capreach;
    an.ver = ver;
    an.watch = watch;
}

// Powered by LeakD
