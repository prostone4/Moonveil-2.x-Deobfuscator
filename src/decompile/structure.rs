// leakd.fr

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

use crate::decompile::decomp_util::{
    expr_vars, mkvar, stat_defs, stat_exprs, term_defs, term_exprs,
};
use crate::ir::cfg::{Block, BlockData, Term, CFG};
use crate::ir::var::{same_var, var_id, var_name, FuncRef, Var};
use crate::syntax::ast::{self, fresh_copy, walk, Kind, Node};

#[derive(Clone, Debug)]
pub struct StructError {
    pub message: String,
    pub block_id: Option<u64>,
    pub emission_limit: bool,
    pub loop_body: Option<HashSet<u64>>,
    pub loop_latches: Vec<u64>,
}

impl StructError {
    pub fn new(message: impl Into<String>) -> StructError {
        StructError {
            message: message.into(),
            block_id: None,
            emission_limit: false,
            loop_body: None,
            loop_latches: Vec::new(),
        }
    }

    pub fn at_block(message: impl Into<String>, block_id: u64) -> StructError {
        StructError {
            message: message.into(),
            block_id: Some(block_id),
            emission_limit: false,
            loop_body: None,
            loop_latches: Vec::new(),
        }
    }

    pub fn loop_error(
        message: impl Into<String>,
        block_id: u64,
        body: &HashSet<u64>,
        latches: &[u64],
    ) -> StructError {
        StructError {
            message: message.into(),
            block_id: Some(block_id),
            emission_limit: false,
            loop_body: Some(body.clone()),
            loop_latches: latches.to_vec(),
        }
    }

    pub fn with_emission_limit(mut self) -> StructError {
        self.emission_limit = true;
        self
    }
}

impl fmt::Display for StructError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl std::error::Error for StructError {}

fn name_of(e: &Node) -> Option<Var> {
    match &*e.k() {
        Kind::Name { var: Some(v), .. } => Some(v.clone()),
        _ => None,
    }
}

fn node_var(n: &Node) -> Option<Var> {
    match &*n.k() {
        Kind::Name { var: Some(v), .. } => Some(v.clone()),
        Kind::MultiRef { var } => Some(var.clone()),
        Kind::SelectN { var, .. } => Some(var.clone()),
        _ => None,
    }
}

fn assign11(st: &Node) -> Option<(Node, Node)> {
    if let Kind::Assign { targets, exprs } = &*st.k() {
        if targets.len() == 1 && exprs.len() == 1 {
            return Some((targets[0].clone(), exprs[0].clone()));
        }
    }
    None
}

fn is_const_expr(e: &Node) -> bool {
    matches!(
        &*e.k(),
        Kind::Number(_) | Kind::Str(_) | Kind::Nil | Kind::TrueE | Kind::FalseE
    )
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

fn term_tag(t: &Option<Term>) -> &'static str {
    match t {
        None => "none",
        Some(Term::Jump(_)) => "jump",
        Some(Term::Cond(..)) => "cond",
        Some(Term::Ret(_)) => "ret",
        Some(Term::Exit) => "exit",
        Some(Term::ForIn(..)) => "forin",
        Some(Term::ForNum(..)) => "fornum",
    }
}

fn num_is_one(n: &crate::common::py::Num) -> bool {
    match *n {
        crate::common::py::Num::Int(i) => i == 1,
        crate::common::py::Num::Float(f) => f == 1.0,
    }
}

pub fn negate(c: &Node) -> Node {
    {
        let k = c.k();
        if let Kind::UnOp { op, operand } = &*k {
            if *op == "not" {
                return unparen(operand);
            }
        }
    }
    {
        let k = c.k();
        if let Kind::BinOp { op, left, right } = &*k {
            if *op == "==" {
                return ast::BinOp("~=", left.clone(), right.clone());
            }
            if *op == "~=" {
                return ast::BinOp("==", left.clone(), right.clone());
            }
        }
    }
    if matches!(&*c.k(), Kind::TrueE) {
        return ast::FalseE();
    }
    if matches!(&*c.k(), Kind::FalseE) {
        return ast::TrueE();
    }
    ast::UnOp("not", c.clone())
}

pub fn ends_flow(stats: &[Node]) -> bool {
    if stats.is_empty() {
        return false;
    }
    let last = stats.last().unwrap();
    match &*last.k() {
        Kind::Return { .. } | Kind::Break | Kind::Continue => true,
        Kind::If(s) => match &s.orelse {
            None => false,
            Some(o) => s.blocks.iter().all(|b| ends_flow(b)) && ends_flow(o),
        },
        _ => false,
    }
}

#[derive(Clone)]
pub struct LoopInfo {
    pub header: Block,
    pub body: HashSet<u64>,
    pub follow: Option<Block>,
    pub kind: Option<&'static str>,
    pub latches: Vec<Block>,
}

impl LoopInfo {
    pub fn new(header: &Block) -> LoopInfo {
        LoopInfo {
            header: header.clone(),
            body: HashSet::new(),
            follow: None,
            kind: None,
            latches: Vec::new(),
        }
    }
}

#[derive(Clone, Default)]
pub struct LoopMap {
    entries: Vec<(u64, LoopInfo)>,
}

impl LoopMap {
    pub fn new() -> LoopMap {
        LoopMap {
            entries: Vec::new(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
    pub fn get(&self, id: u64) -> Option<&LoopInfo> {
        self.entries.iter().find(|(k, _)| *k == id).map(|(_, v)| v)
    }
    pub fn get_mut(&mut self, id: u64) -> Option<&mut LoopInfo> {
        self.entries
            .iter_mut()
            .find(|(k, _)| *k == id)
            .map(|(_, v)| v)
    }
    pub fn contains_key(&self, id: u64) -> bool {
        self.entries.iter().any(|(k, _)| *k == id)
    }
    pub fn insert(&mut self, id: u64, info: LoopInfo) {
        if let Some(slot) = self.entries.iter_mut().find(|(k, _)| *k == id) {
            slot.1 = info;
        } else {
            self.entries.push((id, info));
        }
    }
    pub fn remove(&mut self, id: u64) -> Option<LoopInfo> {
        match self.entries.iter().position(|(k, _)| *k == id) {
            Some(pos) => Some(self.entries.remove(pos).1),
            None => None,
        }
    }
    pub fn keys(&self) -> Vec<u64> {
        self.entries.iter().map(|(k, _)| *k).collect()
    }
    pub fn values(&self) -> impl Iterator<Item = &LoopInfo> {
        self.entries.iter().map(|(_, v)| v)
    }
    pub fn iter(&self) -> impl Iterator<Item = &(u64, LoopInfo)> {
        self.entries.iter()
    }
}

pub struct Structurer {
    pub cfg: CFG,
    pub blocks: Vec<Block>,
    pub order: Vec<Block>,
    pub rpo: HashMap<u64, usize>,
    pub idom: HashMap<u64, Block>,
    pub loops: LoopMap,
    pub emit_count: HashMap<u64, usize>,
    pub loop_header_of: HashMap<u64, u64>,
    pub loop_follow_of: HashMap<u64, Option<u64>>,
    pub active_loop_headers: HashSet<u64>,
    pub acyclic_joins: Option<HashMap<u64, Option<Block>>>,
    pub last_reach: (Vec<(u64, Block)>, Vec<(u64, Block)>),
    pub emit_total: usize,
    pub strict_joins: bool,
    pub loop_label_counter: usize,
    pub active_loop_labels: HashMap<u64, String>,
    pub loop_label_refs: HashSet<String>,
    pub restart_flags: Vec<Var>,
}

impl Structurer {
    pub fn new(mut cfg: CFG) -> Structurer {
        let blocks = cfg.compute_preds();
        let mut st = Structurer {
            cfg,
            blocks,
            order: Vec::new(),
            rpo: HashMap::new(),
            idom: HashMap::new(),
            loops: LoopMap::new(),
            emit_count: HashMap::new(),
            loop_header_of: HashMap::new(),
            loop_follow_of: HashMap::new(),
            active_loop_headers: HashSet::new(),
            loop_label_counter: 0,
            active_loop_labels: HashMap::new(),
            loop_label_refs: HashSet::new(),
            restart_flags: Vec::new(),
            acyclic_joins: None,
            last_reach: (Vec::new(), Vec::new()),
            emit_total: 0,
            strict_joins: false,
        };
        st.compute_rpo();
        let idom = st.dominators();
        st.idom = idom;
        st.find_loops();
        st
    }

    pub fn from_func(f: &FuncRef) -> Result<Structurer, StructError> {
        match f.borrow().cfg.clone() {
            Some(cfg) => Ok(Structurer::new(cfg)),
            None => Err(StructError::new("function has no cfg")),
        }
    }

    pub fn compute_rpo(&mut self) {
        let mut order: Vec<Block> = Vec::new();
        let mut seen: HashSet<u64> = HashSet::new();
        let entry = self.cfg.entry.clone();
        seen.insert(entry.borrow().id);
        let mut stack: Vec<(Block, Vec<Block>, usize)> = Vec::new();
        let first_succs = entry.borrow().succs();
        stack.push((entry, first_succs, 0));
        while !stack.is_empty() {
            let mut nxt: Option<Block> = None;
            {
                let top = stack.last_mut().unwrap();
                while top.2 < top.1.len() {
                    let s = top.1[top.2].clone();
                    top.2 += 1;
                    if !seen.contains(&s.borrow().id) {
                        nxt = Some(s);
                        break;
                    }
                }
            }
            match nxt {
                None => {
                    let (b, _, _) = stack.pop().unwrap();
                    order.push(b);
                }
                Some(n) => {
                    seen.insert(n.borrow().id);
                    let succs = n.borrow().succs();
                    stack.push((n, succs, 0));
                }
            }
        }
        order.reverse();
        self.order = order;
        self.rpo.clear();
        for (i, b) in self.order.iter().enumerate() {
            self.rpo.insert(b.borrow().id, i);
        }
    }

    pub fn dominators(&self) -> HashMap<u64, Block> {
        let order = &self.order;
        let mut idom: HashMap<u64, Block> = HashMap::new();
        if order.is_empty() {
            return idom;
        }
        idom.insert(order[0].borrow().id, order[0].clone());
        let mut changed = true;
        while changed {
            changed = false;
            for b in &order[1..] {
                let mut new: Option<Block> = None;
                for p in b.borrow().preds.clone() {
                    let pid = p.borrow().id;
                    if idom.contains_key(&pid) && self.rpo.contains_key(&pid) {
                        new = Some(match new {
                            None => p,
                            Some(n) => self._intersect(&p, &n, &idom),
                        });
                    }
                }
                if let Some(n) = new {
                    let bid = b.borrow().id;
                    let same = idom.get(&bid).map(|c| Rc::ptr_eq(c, &n)).unwrap_or(false);
                    if !same {
                        idom.insert(bid, n);
                        changed = true;
                    }
                }
            }
        }
        idom
    }

    fn _intersect(&self, a: &Block, b: &Block, idom: &HashMap<u64, Block>) -> Block {
        let mut a = a.clone();
        let mut b = b.clone();
        while !Rc::ptr_eq(&a, &b) {
            let ai = self.rpo[&a.borrow().id];
            let bi = self.rpo[&b.borrow().id];
            if ai > bi {
                let id = a.borrow().id;
                a = idom[&id].clone();
            } else {
                let id = b.borrow().id;
                b = idom[&id].clone();
            }
        }
        a
    }

    pub fn dominates(&self, a: &Block, b: &Block) -> bool {
        let mut b = b.clone();
        loop {
            if Rc::ptr_eq(&b, a) {
                return true;
            }
            let p = match self.idom.get(&b.borrow().id) {
                Some(p) => p.clone(),
                None => return false,
            };
            if Rc::ptr_eq(&p, &b) {
                return false;
            }
            b = p;
        }
    }

    pub fn find_loops(&mut self) {
        let order = self.order.clone();
        for b in &order {
            let bid = b.borrow().id;
            for s in b.borrow().succs() {
                let sid = s.borrow().id;
                let back = self
                    .rpo
                    .get(&sid)
                    .map(|sr| *sr <= self.rpo[&bid] && self.dominates(&s, b))
                    .unwrap_or(false);
                if back {
                    match self.loops.get_mut(sid) {
                        Some(l) => l.latches.push(b.clone()),
                        None => {
                            let mut l = LoopInfo::new(&s);
                            l.latches.push(b.clone());
                            self.loops.insert(sid, l);
                        }
                    }
                }
            }
        }
        for b in &order {
            let bid = b.borrow().id;
            let is_loop_term = matches!(
                &b.borrow().term,
                Some(Term::ForIn(..)) | Some(Term::ForNum(..))
            );
            if is_loop_term && !self.loops.contains_key(bid) {
                self.loops.insert(bid, LoopInfo::new(b));
            }
        }
        let keys = self.loops.keys();
        for hid in keys {
            let (h, latches) = {
                let l = self.loops.get(hid).unwrap();
                (l.header.clone(), l.latches.clone())
            };
            let mut body: HashSet<u64> = HashSet::new();
            body.insert(h.borrow().id);
            let mut stack: Vec<Block> = latches
                .iter()
                .filter(|x| !Rc::ptr_eq(x, &h))
                .cloned()
                .collect();
            while let Some(x) = stack.pop() {
                let xid = x.borrow().id;
                if body.contains(&xid) {
                    continue;
                }
                body.insert(xid);
                for p in x.borrow().preds.clone() {
                    let pid = p.borrow().id;
                    if !body.contains(&pid) && self.rpo.contains_key(&pid) {
                        stack.push(p);
                    }
                }
            }
            let t = h.borrow().term.clone();
            let mut kind: Option<&'static str> = None;
            let mut follow: Option<Block> = None;
            let mut is_for = false;
            match &t {
                Some(Term::ForIn(x)) => {
                    kind = Some("forin");
                    follow = Some(x.3.clone());
                    is_for = true;
                }
                Some(Term::ForNum(x)) => {
                    kind = Some("fornum");
                    follow = Some(x.3.clone());
                    is_for = true;
                }
                _ => {}
            }
            if !is_for {
                let mut exits: Vec<Block> = Vec::new();
                for x in &self.order {
                    if body.contains(&x.borrow().id) {
                        for s in x.borrow().succs() {
                            let sid = s.borrow().id;
                            if !body.contains(&sid) && !exits.iter().any(|e| Rc::ptr_eq(e, &s)) {
                                exits.push(s);
                            }
                        }
                    }
                }
                let mut cond_xor = false;
                let mut cond_ends: Option<(Block, Block)> = None;
                if let Some(Term::Cond(_, x, y)) = &t {
                    let xin = body.contains(&x.borrow().id);
                    let yin = body.contains(&y.borrow().id);
                    if xin != yin {
                        cond_xor = true;
                        cond_ends = Some((x.clone(), y.clone()));
                    }
                }
                if cond_xor {
                    kind = Some("while");
                    let (x, y) = cond_ends.unwrap();
                    let f = if body.contains(&x.borrow().id) { y } else { x };
                    follow = Some(f.clone());
                    if exits.len() > 1
                        && f.borrow().preds.len() == 1
                        && matches!(&f.borrow().term, Some(Term::Jump(_)))
                    {
                        let j = match &f.borrow().term {
                            Some(Term::Jump(j)) => j.clone(),
                            _ => unreachable!(),
                        };
                        let in_exits = exits.iter().any(|e| Rc::ptr_eq(e, &j));
                        let shared_tail = !body.contains(&j.borrow().id)
                            && exits.iter().all(|x| {
                                Rc::ptr_eq(x, &f)
                                    || x.borrow().succs().iter().any(|s| Rc::ptr_eq(s, &j))
                            });
                        if in_exits || shared_tail {
                            kind = Some("loop");
                            follow = Some(j);
                        }
                    }
                } else if latches.len() == 1
                    && matches!(&latches[0].borrow().term, Some(Term::Cond(..)))
                    && !Rc::ptr_eq(&latches[0], &h)
                {
                    let u = latches[0].clone();
                    let ut = u.borrow().term.clone().unwrap();
                    let (a, b) = match ut {
                        Term::Cond(_, a, b) => (a, b),
                        _ => unreachable!(),
                    };
                    let other = if Rc::ptr_eq(&a, &h) { b } else { a };
                    if !body.contains(&other.borrow().id) {
                        kind = Some("repeat");
                        follow = Some(other);
                    } else {
                        kind = Some("loop");
                    }
                } else {
                    kind = Some("loop");
                }
                if follow.is_none() && !exits.is_empty() {
                    follow = Some(self.pick_follow(&exits));
                }
            }
            let l = self.loops.get_mut(hid).unwrap();
            l.body = body;
            l.kind = kind;
            l.follow = follow;
        }
    }

    pub fn reach_size(&self, n: &Block, limit: usize) -> usize {
        let mut seen: HashSet<u64> = HashSet::new();
        let mut stack = vec![n.clone()];
        while !stack.is_empty() && seen.len() < limit {
            let x = stack.pop().unwrap();
            let id = x.borrow().id;
            if !seen.insert(id) {
                continue;
            }
            stack.extend(x.borrow().succs());
        }
        seen.len()
    }

    pub fn pick_follow(&self, exits: &[Block]) -> Block {
        let mut best: Option<((u8, i64, usize), Block)> = None;
        for e in exits {
            let terminal = self.is_terminal(e);
            let key = (
                if terminal { 1u8 } else { 0u8 },
                -(self.reach_size(e, 5000) as i64),
                *self.rpo.get(&e.borrow().id).unwrap_or(&0),
            );
            if best.as_ref().map(|b| key < b.0).unwrap_or(true) {
                best = Some((key, e.clone()));
            }
        }
        best.unwrap().1
    }

    pub fn is_terminal(&self, n: &Block) -> bool {
        let mut seen: HashSet<u64> = HashSet::new();
        let mut stack = vec![n.clone()];
        while let Some(x) = stack.pop() {
            let id = x.borrow().id;
            if !seen.insert(id) {
                continue;
            }
            if !self.dominates(n, &x) {
                return false;
            }
            if seen.len() > 2000 {
                return false;
            }
            stack.extend(x.borrow().succs());
        }
        true
    }

    pub fn region_reach(&self, start: &Block, bounds: &HashSet<u64>) -> Vec<(u64, Block)> {
        let mut seen: Vec<(u64, Block)> = Vec::new();
        let mut ids: HashSet<u64> = HashSet::new();
        let mut stack = vec![start.clone()];
        while let Some(x) = stack.pop() {
            let id = x.borrow().id;
            if ids.contains(&id) {
                continue;
            }
            ids.insert(id);
            seen.push((id, x.clone()));
            if bounds.contains(&id) {
                continue;
            }
            stack.extend(x.borrow().succs());
        }
        seen
    }

    pub fn use_acyclic_joins(&mut self) -> bool {
        if !self.loops.is_empty() {
            return false;
        }
        for b in &self.order {
            let bid = b.borrow().id;
            let t = b.borrow().term.clone();
            if !matches!(
                t,
                Some(Term::Jump(_)) | Some(Term::Cond(..)) | Some(Term::Ret(_)) | Some(Term::Exit)
            ) {
                return false;
            }
            let bit = self.rpo[&bid];
            for s in b.borrow().succs() {
                let sid = s.borrow().id;
                if self.rpo[&sid] <= bit {
                    return false;
                }
            }
        }
        let end_rank = self.order.len();
        let mut parents: HashMap<u64, Option<Block>> = HashMap::new();
        for b in self.order.iter().rev() {
            let succs = b.borrow().succs();
            let mut join: Option<Block> = succs.first().cloned();
            for other in succs.iter().skip(1) {
                join = intersect_joins(join, Some(other.clone()), &self.rpo, &parents, end_rank);
            }
            parents.insert(b.borrow().id, join);
        }
        self.acyclic_joins = Some(parents);
        true
    }

    pub fn merge_point(
        &mut self,
        n: &Block,
        loop_: Option<&LoopInfo>,
        stop: Option<&Block>,
    ) -> Option<Block> {
        if let Some(joins) = &self.acyclic_joins {
            self.last_reach = (Vec::new(), Vec::new());
            return joins.get(&n.borrow().id).cloned().flatten();
        }
        let (a, b) = match &n.borrow().term {
            Some(Term::Cond(_, a, b)) => (a.clone(), b.clone()),
            _ => return None,
        };
        let mut bounds: HashSet<u64> = HashSet::new();
        if let Some(l) = loop_ {
            bounds.insert(l.header.borrow().id);
            if let Some(f) = &l.follow {
                bounds.insert(f.borrow().id);
            }
        }
        if let Some(st) = stop {
            bounds.insert(st.borrow().id);
        }
        let ra = self.region_reach(&a, &bounds);
        let rb = self.region_reach(&b, &bounds);
        let mut common: Vec<(u64, Block)> = ra
            .iter()
            .filter(|(k, _)| rb.iter().any(|(k2, _)| k2 == k))
            .cloned()
            .collect();
        self.last_reach = (ra, rb);
        if common.is_empty() {
            return None;
        }
        let inf: usize = 1 << 30;
        let rank = |x: &Block, rpo: &HashMap<u64, usize>| -> usize {
            let id = x.borrow().id;
            if bounds.contains(&id) {
                inf + if stop.map(|s| Rc::ptr_eq(x, s)).unwrap_or(false) {
                    0
                } else {
                    1
                }
            } else {
                *rpo.get(&id).unwrap_or(&(inf - 1))
            }
        };
        common.sort_by_key(|(_, x)| rank(x, &self.rpo));
        if self.strict_joins {
            let exact = common
                .iter()
                .find(|(_, m)| !self.is_bypassed(m, &a, &b, &bounds, loop_));
            if let Some((_, m)) = exact {
                return Some(m.clone());
            }
        }
        common.first().map(|(_, b)| b.clone())
    }

    fn is_bypassed(
        &self,
        m: &Block,
        a: &Block,
        b: &Block,
        bounds: &HashSet<u64>,
        loop_: Option<&LoopInfo>,
    ) -> bool {
        let mid = m.borrow().id;
        if bounds.contains(&mid) {
            return false;
        }
        let mut blocked = bounds.clone();
        blocked.insert(mid);
        let mut around: HashSet<u64> = HashSet::new();
        for s in [a, b] {
            around.extend(self.region_reach(s, &blocked).iter().map(|(k, _)| *k));
        }
        let exits: Vec<u64> = loop_
            .iter()
            .flat_map(|l| std::iter::once(&l.header).chain(l.follow.iter()))
            .map(|x| x.borrow().id)
            .collect();
        self.region_reach(m, bounds).iter().any(|(k, x)| {
            let x = x.borrow();
            let tiny_return = matches!(x.term, Some(Term::Ret(_))) && x.stats.len() <= 2;
            *k != mid && around.contains(k) && !exits.contains(k) && !tiny_return
        })
    }

    pub fn emit(
        &mut self,
        mut n: Option<Block>,
        stop: Option<&Block>,
        loop_: Option<&LoopInfo>,
        depth: usize,
        at_header: bool,
    ) -> Result<Vec<Node>, StructError> {
        if depth > 4000 {
            return Err(StructError::new("structuring too deep"));
        }
        let mut out: Vec<Node> = Vec::new();
        let mut first = true;
        while let Some(bn) = n.clone() {
            if let Some(st) = stop {
                if Rc::ptr_eq(&bn, st) {
                    break;
                }
            }
            if let Some(lp) = loop_ {
                if let Some(follow) = &lp.follow {
                    if Rc::ptr_eq(&bn, follow) {
                        out.push(ast::Break());
                        break;
                    }
                }
                if Rc::ptr_eq(&bn, &lp.header) && !(first && at_header) {
                    out.push(ast::Continue());
                    break;
                }
            }
            first = false;
            let nid = bn.borrow().id;
            let found = self.loops.get(nid).cloned();
            if let Some(l) = found {
                let same = loop_
                    .map(|lp| lp.header.borrow().id == l.header.borrow().id)
                    .unwrap_or(false);
                if !same {
                    let label = format!(
                        "leakd_lp{}_{}",
                        l.header.borrow().id,
                        self.loop_label_counter
                    );
                    self.loop_label_counter += 1;
                    let st = self.emit_loop(&l, depth, &label)?;
                    if self.loop_label_refs.contains(label.as_str()) {
                        self.lower_restarts(&st, &label);
                    }
                    let is_goto = matches!(&*st.k(), crate::syntax::ast::Kind::Goto { .. });
                    out.push(st);
                    if is_goto {
                        break;
                    }
                    n = l.follow.clone();
                    if n.is_none() {
                        break;
                    }
                    continue;
                }
            }
            let c = self.emit_count.get(&nid).copied().unwrap_or(0) + 1;
            self.emit_count.insert(nid, c);
            self.emit_total += 1;
            if c > 200 || self.emit_total > 200000 {
                return Err(StructError::at_block(
                    "block emitted too many times (irreducible flow)",
                    nid,
                )
                .with_emission_limit());
            }
            out.extend(bn.borrow().stats.iter().cloned());
            let t = match bn.borrow().term.clone() {
                Some(t) => t,
                None => {
                    return Err(StructError::new("unexpected terminator None"));
                }
            };
            let tag = term_tag(&Some(t.clone()));
            match t {
                Term::Jump(nb) => {
                    n = Some(nb);
                    continue;
                }
                Term::Ret(exprs) => {
                    out.push(ast::Return(exprs));
                    break;
                }
                Term::Exit => break,
                Term::Cond(cond, x, y) => {
                    let m0 = self.merge_point(&bn, loop_, stop);
                    let mut inner_stop = m0.clone();
                    let mut m = m0;
                    if let Some(st) = stop {
                        let m_is_stop = m.as_ref().map(|mm| Rc::ptr_eq(mm, st)).unwrap_or(false);
                        if !m_is_stop {
                            let bound = m
                                .as_ref()
                                .map(|mm| match loop_ {
                                    Some(lp) => {
                                        Rc::ptr_eq(mm, &lp.header)
                                            || lp
                                                .follow
                                                .as_ref()
                                                .map(|f| Rc::ptr_eq(mm, f))
                                                .unwrap_or(false)
                                    }
                                    None => false,
                                })
                                .unwrap_or(false);
                            let sid = st.borrow().id;
                            let in_reach = self.last_reach.0.iter().any(|(k, _)| *k == sid)
                                || self.last_reach.1.iter().any(|(k, _)| *k == sid);
                            if m.is_none() || (bound && in_reach) {
                                inner_stop = Some(st.clone());
                                m = None;
                            }
                        }
                    }
                    let then_b =
                        self.emit(Some(x), inner_stop.as_ref(), loop_, depth + 1, false)?;
                    let else_b =
                        self.emit(Some(y), inner_stop.as_ref(), loop_, depth + 1, false)?;
                    let orelse = if else_b.is_empty() {
                        None
                    } else {
                        Some(else_b)
                    };
                    out.push(ast::If(vec![cond], vec![then_b], orelse));
                    if m.is_none() {
                        break;
                    }
                    n = m;
                    continue;
                }
                _ => return Err(StructError::new(format!("unexpected terminator {}", tag))),
            }
        }
        Ok(out)
    }

    fn emit_loop(&mut self, l: &LoopInfo, depth: usize, label: &str) -> Result<Node, StructError> {
        let hid = l.header.borrow().id;
        if self.active_loop_headers.contains(&hid) {
            let active = self
                .active_loop_labels
                .get(&hid)
                .cloned()
                .unwrap_or_else(|| label.to_string());
            self.loop_label_refs.insert(active.clone());
            return Ok(ast::Goto(&active));
        }
        self.active_loop_headers.insert(hid);
        self.active_loop_labels.insert(hid, label.to_string());
        let r = self._emit_loop(l, depth);
        self.active_loop_headers.remove(&hid);
        self.active_loop_labels.remove(&hid);
        let st = r?;
        self.loop_header_of.insert(st.id, hid);
        self.loop_follow_of
            .insert(st.id, l.follow.as_ref().map(|f| f.borrow().id));
        Ok(st)
    }

    fn lower_restarts(&mut self, owner: &Node, label: &str) {
        let flag = mkvar("restart", "local");
        let mut used = false;
        match &mut *owner.km() {
            Kind::While { body, .. } | Kind::Repeat { body, .. } => {
                lower_in(body, label, &flag, 0, &mut used);
                if used {
                    body.insert(0, set_flag(&flag, false));
                }
            }
            Kind::NumFor(s) => {
                lower_in(&mut s.body, label, &flag, 0, &mut used);
                if used {
                    s.body.insert(0, set_flag(&flag, false));
                }
            }
            Kind::GenFor(s) => {
                lower_in(&mut s.body, label, &flag, 0, &mut used);
                if used {
                    s.body.insert(0, set_flag(&flag, false));
                }
            }
            _ => {}
        }
        if used {
            self.restart_flags.push(flag);
        }
    }

    fn _emit_loop(&mut self, l: &LoopInfo, depth: usize) -> Result<Node, StructError> {
        let h = l.header.clone();
        let hid = h.borrow().id;
        let t = h.borrow().term.clone();
        let c = self.emit_count.get(&hid).copied().unwrap_or(0) + 1;
        self.emit_count.insert(hid, c);
        if c > 250 || self.emit_total > 200000 {
            let latches: Vec<u64> = l.latches.iter().map(|x| x.borrow().id).collect();
            return Err(StructError::loop_error(
                "loop emitted too many times",
                hid,
                &l.body,
                &latches,
            ));
        }
        match l.kind {
            Some("forin") => {
                let (names, exprs, body_b) = match &t {
                    Some(Term::ForIn(x)) => (x.0.clone(), x.1.clone(), x.2.clone()),
                    _ => return Err(StructError::new("forin loop without a forin header")),
                };
                let mut body = self.emit(Some(body_b), None, Some(l), depth + 1, false)?;
                strip_continue(&mut body);
                let mut ns: Vec<String> = Vec::new();
                let mut vs: Vec<Var> = Vec::new();
                for n in &names {
                    if let Kind::Name { name, var } = &*n.k() {
                        ns.push(name.to_string());
                        if let Some(v) = var {
                            vs.push(v.clone());
                        }
                    }
                }
                let node = ast::GenFor(ns, exprs, body);
                if let Kind::GenFor(s) = &mut *node.km() {
                    s.vars = Some(vs);
                }
                Ok(node)
            }
            Some("fornum") => {
                let (var, exprs, body_b) = match &t {
                    Some(Term::ForNum(x)) => (x.0.clone(), x.1.clone(), x.2.clone()),
                    _ => return Err(StructError::new("fornum loop without a fornum header")),
                };
                let mut body = self.emit(Some(body_b), None, Some(l), depth + 1, false)?;
                strip_continue(&mut body);
                let start = exprs.first().cloned().unwrap_or_else(ast::Nil);
                let limit = exprs.get(1).cloned().unwrap_or_else(ast::Nil);
                let mut step = exprs.get(2).cloned();
                let step_one = match &step {
                    Some(st) => match &*st.k() {
                        Kind::Number(n) => num_is_one(&n.to_num()),
                        _ => false,
                    },
                    None => false,
                };
                if step_one {
                    step = None;
                }
                let name = match &*var.k() {
                    Kind::Name { name, .. } => name.to_string(),
                    _ => String::new(),
                };
                let lv = name_of(&var);
                let node = ast::NumFor(&name, start, limit, step, body);
                if let Kind::NumFor(s) = &mut *node.km() {
                    s.vars = Some(lv.into_iter().collect());
                }
                Ok(node)
            }
            Some("while") => {
                let (cond, x, y) = match &t {
                    Some(Term::Cond(c, x, y)) => (c.clone(), x.clone(), y.clone()),
                    _ => return Err(StructError::new("while loop without a cond header")),
                };
                let inb = if l.body.contains(&x.borrow().id) {
                    x.clone()
                } else {
                    y.clone()
                };
                let cond2 = if Rc::ptr_eq(&inb, &x) {
                    cond.clone()
                } else {
                    negate(&cond)
                };
                let mut body = self.emit(Some(inb), None, Some(l), depth + 1, false)?;
                let hstats = h.borrow().stats.clone();
                if !hstats.is_empty() {
                    let mut all: Vec<Node> = hstats;
                    all.push(ast::If(
                        vec![negate(&cond2)],
                        vec![vec![ast::Break()]],
                        None,
                    ));
                    strip_continue(&mut body);
                    all.extend(body);
                    Ok(ast::While(ast::TrueE(), all))
                } else {
                    strip_continue(&mut body);
                    Ok(ast::While(cond2, body))
                }
            }
            _ => {
                let saved = self.loops.remove(hid);
                let r = self.emit(Some(h.clone()), None, Some(l), depth + 1, true);
                if let Some(s) = saved {
                    self.loops.insert(hid, s);
                }
                let mut body = r?;
                strip_continue(&mut body);
                Ok(ast::While(ast::TrueE(), body))
            }
        }
    }

    pub fn run(&mut self) -> Result<Vec<Node>, StructError> {
        let entry = self.cfg.entry.clone();
        self.emit(Some(entry), None, None, 0, false)
    }
}

// leakd.fr - by prostone

fn flag_name(flag: &Var) -> Node {
    ast::Name(&var_name(flag), Some(flag.clone()))
}

fn set_flag(flag: &Var, value: bool) -> Node {
    let v = if value { ast::TrueE() } else { ast::FalseE() };
    ast::Assign(vec![flag_name(flag)], vec![v])
}

fn lower_in(
    stats: &mut Vec<Node>,
    label: &str,
    flag: &Var,
    nested: usize,
    used: &mut bool,
) -> bool {
    let mut found = false;
    let mut out: Vec<Node> = Vec::with_capacity(stats.len());
    for st in stats.drain(..) {
        let is_target = matches!(&*st.k(), Kind::Goto { label: l } if &**l == label);
        if is_target {
            if nested == 0 {
                out.push(ast::Continue());
            } else {
                *used = true;
                found = true;
                out.push(set_flag(flag, true));
                out.push(ast::Break());
            }
            continue;
        }
        let mut forwarded = false;
        match &mut *st.km() {
            Kind::If(s) => {
                for b in s.blocks.iter_mut() {
                    found |= lower_in(b, label, flag, nested, used);
                }
                if let Some(e) = s.orelse.as_mut() {
                    found |= lower_in(e, label, flag, nested, used);
                }
            }
            Kind::While { body, .. } | Kind::Repeat { body, .. } => {
                forwarded = lower_in(body, label, flag, nested + 1, used);
            }
            Kind::NumFor(s) => {
                forwarded = lower_in(&mut s.body, label, flag, nested + 1, used);
            }
            Kind::GenFor(s) => {
                forwarded = lower_in(&mut s.body, label, flag, nested + 1, used);
            }
            _ => {}
        }
        out.push(st);
        if forwarded {
            let next = if nested == 0 {
                ast::Continue()
            } else {
                found = true;
                ast::Break()
            };
            out.push(ast::If(vec![flag_name(flag)], vec![vec![next]], None));
        }
    }
    *stats = out;
    found
}

fn intersect_joins(
    mut a: Option<Block>,
    mut b: Option<Block>,
    ranks: &HashMap<u64, usize>,
    parents: &HashMap<u64, Option<Block>>,
    end_rank: usize,
) -> Option<Block> {
    loop {
        let same = match (&a, &b) {
            (None, None) => true,
            (Some(x), Some(y)) => Rc::ptr_eq(x, y),
            _ => false,
        };
        if same {
            return a;
        }
        let ra = a
            .as_ref()
            .map(|x| ranks[&x.borrow().id])
            .unwrap_or(end_rank);
        let rb = b
            .as_ref()
            .map(|x| ranks[&x.borrow().id])
            .unwrap_or(end_rank);
        if ra < rb {
            let id = a.as_ref().unwrap().borrow().id;
            a = parents[&id].clone();
        } else {
            let id = b.as_ref().unwrap().borrow().id;
            b = parents[&id].clone();
        }
    }
}

pub fn strip_continue(body: &mut Vec<Node>) {
    while body
        .last()
        .map(|b| matches!(&*b.k(), Kind::Continue))
        .unwrap_or(false)
    {
        body.pop();
    }
    let is_if = body
        .last()
        .map(|b| matches!(&*b.k(), Kind::If(_)))
        .unwrap_or(false);
    if is_if {
        let last = body.last().unwrap().clone();
        let mut km = last.km();
        if let Kind::If(s) = &mut *km {
            for b in s.blocks.iter_mut() {
                strip_continue_tail(b);
            }
            if let Some(o) = s.orelse.as_mut() {
                strip_continue_tail(o);
            }
        }
    }
}

pub fn strip_continue_tail(b: &mut Vec<Node>) {
    while b
        .last()
        .map(|x| matches!(&*x.k(), Kind::Continue))
        .unwrap_or(false)
    {
        b.pop();
    }
    let is_if = b
        .last()
        .map(|x| matches!(&*x.k(), Kind::If(_)))
        .unwrap_or(false);
    if is_if {
        let last = b.last().unwrap().clone();
        let mut km = last.km();
        if let Kind::If(s) = &mut *km {
            for bb in s.blocks.iter_mut() {
                strip_continue_tail(bb);
            }
            if let Some(o) = s.orelse.as_mut() {
                strip_continue_tail(o);
            }
        }
    }
}

pub fn has_loop_continue(stats: &[Node]) -> bool {
    for s in stats {
        match &*s.k() {
            Kind::Continue => return true,
            Kind::If(st) => {
                if st.blocks.iter().any(|b| has_loop_continue(b))
                    || st
                        .orelse
                        .as_ref()
                        .map(|o| has_loop_continue(o))
                        .unwrap_or(false)
                {
                    return true;
                }
            }
            Kind::Do { body } => {
                if has_loop_continue(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub fn has_break(stats: &[Node]) -> bool {
    for s in stats {
        match &*s.k() {
            Kind::Break => return true,
            Kind::If(st) => {
                if st.blocks.iter().any(|b| has_break(b))
                    || st.orelse.as_ref().map(|o| has_break(o)).unwrap_or(false)
                {
                    return true;
                }
            }
            Kind::Do { body } => {
                if has_break(body) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

pub fn cleanup_with(stats: Vec<Node>, lmap: &mut HashMap<u64, u64>) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::new();
    for s in stats {
        let mut skip_tail = false;
        if matches!(&*s.k(), Kind::If(_)) {
            let (tests, blocks, orelse) = if_parts(&s);
            let new_blocks: Vec<Vec<Node>> =
                blocks.into_iter().map(|b| cleanup_with(b, lmap)).collect();
            let mut orelse = match orelse {
                Some(o) => {
                    let c = cleanup_with(o, lmap);
                    if c.is_empty() {
                        None
                    } else {
                        Some(c)
                    }
                }
                None => None,
            };
            let mut tests = tests;
            let mut blocks = new_blocks;
            if tests.len() == 1 && blocks[0].is_empty() && orelse.is_some() {
                tests = vec![negate(&tests[0])];
                blocks = vec![orelse.take().unwrap()];
            }
            if tests.len() == 1 && blocks[0].is_empty() && orelse.is_none() {
                out.push(ast::If(tests, vec![Vec::new()], None));
                continue;
            }
            if orelse.is_some() && ends_flow(blocks.last().unwrap()) && tests.len() == 1 {
                let rest = orelse.take();
                set_if_parts(&s, tests.clone(), blocks, None);
                out.push(s);
                out.extend(rest.unwrap());
                continue;
            }
            if let Some(o) = &orelse {
                if o.len() == 1 && matches!(&*o[0].k(), Kind::If(_)) {
                    let inner = o[0].clone();
                    let ik = inner.k();
                    if let Kind::If(ist) = &*ik {
                        tests.extend(ist.tests.iter().cloned());
                        blocks.extend(ist.blocks.iter().cloned());
                        orelse = ist.orelse.clone();
                    }
                }
            }
            set_if_parts(&s, tests, blocks, orelse);
            out.push(s);
        } else if matches!(&*s.k(), Kind::While { .. }) {
            let (cond, body) = match &*s.k() {
                Kind::While { cond, body } => (cond.clone(), body.as_ref().clone()),
                _ => unreachable!(),
            };
            let new_body = cleanup_with(body, lmap);
            let cond_true = matches!(&*cond.k(), Kind::TrueE);
            if cond_true && !new_body.is_empty() {
                let last = new_body.last().unwrap().clone();
                let lk = last.k();
                if let Kind::If(st) = &*lk {
                    if st.tests.len() == 1
                        && st.orelse.is_none()
                        && st.blocks[0].len() == 1
                        && matches!(&*st.blocks[0][0].k(), Kind::Break)
                    {
                        let inner: Vec<Node> = new_body[..new_body.len() - 1].to_vec();
                        if !has_loop_continue(&inner) && !has_break(&inner) {
                            let r = ast::Repeat(inner, st.tests[0].clone());
                            if let Some(h) = lmap.get(&s.id) {
                                lmap.insert(r.id, *h);
                            }
                            out.push(r);
                            continue;
                        }
                    }
                }
            }
            if cond_true && !new_body.is_empty() {
                let first = new_body[0].clone();
                let fk = first.k();
                if let Kind::If(st) = &*fk {
                    if st.tests.len() == 1
                        && st.orelse.is_none()
                        && st.blocks[0].len() == 1
                        && matches!(&*st.blocks[0][0].k(), Kind::Break)
                    {
                        let w = ast::While(negate(&st.tests[0]), new_body[1..].to_vec());
                        if let Some(h) = lmap.get(&s.id) {
                            lmap.insert(w.id, *h);
                        }
                        out.push(w);
                        continue;
                    }
                }
            }
            if let Kind::While { body, .. } = &mut *s.km() {
                *body = Box::new(new_body);
            }
            out.push(s);
        } else if matches!(&*s.k(), Kind::Repeat { .. }) {
            let body = match &*s.k() {
                Kind::Repeat { body, .. } => body.as_ref().clone(),
                _ => unreachable!(),
            };
            let new_body = cleanup_with(body, lmap);
            if let Kind::Repeat { body, .. } = &mut *s.km() {
                *body = Box::new(new_body);
            }
            out.push(s);
        } else if matches!(&*s.k(), Kind::NumFor(_) | Kind::GenFor(_)) {
            let body = match &*s.k() {
                Kind::NumFor(st) => st.body.clone(),
                Kind::GenFor(st) => st.body.clone(),
                _ => unreachable!(),
            };
            let new_body = cleanup_with(body, lmap);
            match &mut *s.km() {
                Kind::NumFor(st) => st.body = new_body,
                Kind::GenFor(st) => st.body = new_body,
                _ => unreachable!(),
            }
            out.push(s);
        } else if matches!(&*s.k(), Kind::Do { .. }) {
            let body = match &*s.k() {
                Kind::Do { body } => body.clone(),
                _ => unreachable!(),
            };
            let new_body = cleanup_with(body, lmap);
            if let Kind::Do { body } = &mut *s.km() {
                *body = new_body;
            }
            out.push(s);
        } else {
            out.push(s);
        }
        if let Some(last) = out.last() {
            if matches!(&*last.k(), Kind::Return { .. } | Kind::Break) {
                skip_tail = true;
            }
        }
        if skip_tail {
            break;
        }
    }
    out
}

fn if_parts(n: &Node) -> (Vec<Node>, Vec<Vec<Node>>, Option<Vec<Node>>) {
    let k = n.k();
    match &*k {
        Kind::If(st) => (st.tests.clone(), st.blocks.clone(), st.orelse.clone()),
        _ => (Vec::new(), vec![Vec::new()], None),
    }
}

fn set_if_parts(n: &Node, tests: Vec<Node>, blocks: Vec<Vec<Node>>, orelse: Option<Vec<Node>>) {
    if let Kind::If(st) = &mut *n.km() {
        st.tests = tests;
        st.blocks = blocks;
        st.orelse = orelse;
    }
}

fn _reads(stat: &Node, vs: &HashSet<u64>) -> bool {
    for e in stat_exprs(stat) {
        let mut ns: Vec<Node> = Vec::new();
        expr_vars(&e, &mut ns);
        if ns.iter().any(|n| {
            node_var(n)
                .map(|v| vs.contains(&var_id(&v)))
                .unwrap_or(false)
        }) {
            return true;
        }
    }
    false
}

pub fn hoist_exit_assignments(st: &mut Structurer) -> bool {
    let byid: HashMap<u64, Block> = st
        .blocks
        .iter()
        .map(|b| (b.borrow().id, b.clone()))
        .collect();
    let mut changed = false;
    let loops: Vec<LoopInfo> = st.loops.values().cloned().collect();
    for l in &loops {
        let h = l.header.clone();
        let e = match &l.follow {
            Some(e) => e.clone(),
            None => continue,
        };
        if !matches!(l.kind, Some("forin") | Some("fornum") | Some("while")) {
            continue;
        }
        let eid = e.borrow().id;
        if l.body.contains(&eid) {
            continue;
        }
        let preds = e.borrow().preds.clone();
        if preds.len() != 1 || !Rc::ptr_eq(&preds[0], &h) {
            continue;
        }
        let estats = e.borrow().stats.clone();
        if estats.is_empty() || !matches!(&e.borrow().term, Some(Term::Jump(_))) {
            continue;
        }
        let mut vlist: Vec<Var> = Vec::new();
        let mut vok = true;
        for x in &estats {
            let mut kept = false;
            if let Some((target, expr)) = assign11(x) {
                if let Kind::Name { var: Some(v), .. } = &*target.k() {
                    if is_const_expr(&expr) {
                        vlist.push(v.clone());
                        kept = true;
                    }
                }
            }
            if !kept {
                vok = false;
                break;
            }
        }
        if !vok || vlist.is_empty() {
            continue;
        }
        let mut seen_ids: HashSet<u64> = HashSet::new();
        let mut dup = false;
        let mut ids: Vec<u64> = Vec::new();
        for v in &vlist {
            let id = var_id(v);
            if !seen_ids.insert(id) {
                dup = true;
            }
            ids.push(id);
        }
        if dup {
            continue;
        }
        let vs: HashSet<u64> = ids.iter().copied().collect();
        let body: Vec<Block> = l.body.iter().filter_map(|i| byid.get(i).cloned()).collect();
        let mut ok = true;
        for b in &body {
            let stats = b.borrow().stats.clone();
            for x in &stats {
                if _reads(x, &vs) {
                    ok = false;
                }
            }
            for te in term_exprs(b) {
                let mut ns: Vec<Node> = Vec::new();
                expr_vars(&te, &mut ns);
                if ns.iter().any(|n| {
                    node_var(n)
                        .map(|v| vs.contains(&var_id(&v)))
                        .unwrap_or(false)
                }) {
                    ok = false;
                }
            }
            for x in &stats {
                for v in stat_defs(x) {
                    if vs.contains(&var_id(&v)) {
                        ok = false;
                    }
                }
            }
            for v in term_defs(b) {
                if vs.contains(&var_id(&v)) {
                    ok = false;
                }
            }
        }
        if !ok {
            continue;
        }
        'outer: for b in &body {
            for t in b.borrow().succs() {
                let tid = t.borrow().id;
                if l.body.contains(&tid) || Rc::ptr_eq(&t, &e) {
                    continue;
                }
                let mut done: HashSet<u64> = HashSet::new();
                for x in t.borrow().stats.clone() {
                    let rem: HashSet<u64> = vs.difference(&done).copied().collect();
                    if _reads(&x, &rem) {
                        ok = false;
                        break;
                    }
                    for v in stat_defs(&x) {
                        let vid = var_id(&v);
                        if vs.contains(&vid) {
                            done.insert(vid);
                        }
                    }
                }
                if ok && done != vs {
                    ok = false;
                }
                if !ok {
                    break 'outer;
                }
            }
        }
        let pre: Vec<Block> = h
            .borrow()
            .preds
            .iter()
            .filter(|p| !l.body.contains(&p.borrow().id))
            .cloned()
            .collect();
        if !ok || pre.len() != 1 || !matches!(&pre[0].borrow().term, Some(Term::Jump(_))) {
            continue;
        }
        {
            let mut pd = pre[0].borrow_mut();
            pd.stats.extend(estats.iter().cloned());
        }
        e.borrow_mut().stats.clear();
        changed = true;
    }
    changed
}

// prostone - leakd.fr

pub fn tail_duplicate(cfg: &mut CFG, block_id: u64) -> bool {
    let target = cfg.blocks().into_iter().find(|b| b.borrow().id == block_id);
    let target = match target {
        Some(t) => t,
        None => return false,
    };
    if Rc::ptr_eq(&target, &cfg.entry) {
        return false;
    }
    let t = match target.borrow().term.clone() {
        Some(t) => t,
        None => return false,
    };
    if !matches!(
        t,
        Term::Jump(_) | Term::Cond(..) | Term::Exit | Term::Ret(_)
    ) {
        return false;
    }
    cfg.compute_preds();
    let preds = target.borrow().preds.clone();
    if preds.len() < 2 {
        return false;
    }
    for p in &preds[1..] {
        let stats: Vec<Node> = target.borrow().stats.iter().map(fresh_copy).collect();
        let clone = BlockData::new(stats);
        let cterm = match &t {
            Term::Jump(b) => Term::Jump(b.clone()),
            Term::Cond(e, x, y) => Term::Cond(fresh_copy(e), x.clone(), y.clone()),
            Term::Ret(exprs) => Term::Ret(exprs.iter().map(fresh_copy).collect()),
            _ => Term::Exit,
        };
        clone.borrow_mut().term = Some(cterm);
        let pt = match p.borrow().term.clone() {
            Some(pt) => pt,
            None => continue,
        };
        match pt {
            Term::Jump(tb) => {
                if Rc::ptr_eq(&tb, &target) {
                    p.borrow_mut().term = Some(Term::Jump(clone));
                }
            }
            Term::Cond(e, x, y) => {
                if Rc::ptr_eq(&x, &target) {
                    p.borrow_mut().term = Some(Term::Cond(e, clone.clone(), y));
                } else if Rc::ptr_eq(&y, &target) {
                    p.borrow_mut().term = Some(Term::Cond(e, x, clone.clone()));
                }
            }
            Term::ForIn(t) => {
                let (a, c, b, ex) = *t;
                if Rc::ptr_eq(&b, &target) {
                    p.borrow_mut().term = Some(Term::ForIn(Box::new((a, c, clone.clone(), ex))));
                } else if Rc::ptr_eq(&ex, &target) {
                    p.borrow_mut().term = Some(Term::ForIn(Box::new((a, c, b, clone.clone()))));
                }
            }
            Term::ForNum(t) => {
                let (v, c, b, ex) = *t;
                if Rc::ptr_eq(&b, &target) {
                    p.borrow_mut().term = Some(Term::ForNum(Box::new((v, c, clone.clone(), ex))));
                } else if Rc::ptr_eq(&ex, &target) {
                    p.borrow_mut().term = Some(Term::ForNum(Box::new((v, c, b, clone.clone()))));
                }
            }
            _ => {}
        }
    }
    true
}

fn map_block(b: &Block, cmap: &HashMap<u64, Block>) -> Block {
    match cmap.get(&b.borrow().id) {
        Some(c) => c.clone(),
        None => b.clone(),
    }
}

fn _remap_term(t: Option<&Term>, cmap: &HashMap<u64, Block>) -> Option<Term> {
    match t {
        None => None,
        Some(Term::Jump(b)) => Some(Term::Jump(map_block(b, cmap))),
        Some(Term::Cond(e, x, y)) => Some(Term::Cond(
            fresh_copy(e),
            map_block(x, cmap),
            map_block(y, cmap),
        )),
        Some(Term::Ret(exprs)) => Some(Term::Ret(exprs.iter().map(fresh_copy).collect())),
        Some(Term::ForIn(t)) => {
            let (a, c, b, e) = &**t;
            Some(Term::ForIn(Box::new((
                a.clone(),
                c.clone(),
                map_block(b, cmap),
                map_block(e, cmap),
            ))))
        }
        Some(Term::ForNum(t)) => {
            let (v, c, b, e) = &**t;
            Some(Term::ForNum(Box::new((
                v.clone(),
                c.clone(),
                map_block(b, cmap),
                map_block(e, cmap),
            ))))
        }
        Some(other) => Some(other.clone()),
    }
}

pub fn duplicate_loop(cfg: &mut CFG, header_id: u64, body_ids: &HashSet<u64>) -> bool {
    let blocks: HashMap<u64, Block> = cfg
        .blocks()
        .iter()
        .map(|b| (b.borrow().id, b.clone()))
        .collect();
    let header = match blocks.get(&header_id) {
        Some(h) => h.clone(),
        None => return false,
    };
    if !body_ids.contains(&header_id) {
        return false;
    }
    cfg.compute_preds();
    let outside: Vec<Block> = header
        .borrow()
        .preds
        .iter()
        .filter(|p| !body_ids.contains(&p.borrow().id))
        .cloned()
        .collect();
    if outside.len() < 2 {
        return false;
    }
    let mut cmap: HashMap<u64, Block> = HashMap::new();
    for bid in body_ids {
        cmap.insert(*bid, BlockData::new(Vec::new()));
    }
    for bid in body_ids {
        let b = match blocks.get(bid) {
            Some(b) => b.clone(),
            None => return false,
        };
        let stats: Vec<Node> = b.borrow().stats.iter().map(fresh_copy).collect();
        let term = b.borrow().term.clone();
        let ct = _remap_term(term.as_ref(), &cmap);
        let c = cmap.get(bid).unwrap().clone();
        let mut cd = c.borrow_mut();
        cd.stats = stats;
        cd.term = ct;
    }
    let cloned_header = cmap[&header_id].clone();
    for p in &outside[1..] {
        let pt = match p.borrow().term.clone() {
            Some(pt) => pt,
            None => continue,
        };
        match pt {
            Term::Jump(tb) => {
                if tb.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::Jump(cloned_header.clone()));
                }
            }
            Term::Cond(e, x, y) => {
                if x.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::Cond(e, cloned_header.clone(), y));
                } else if y.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::Cond(e, x, cloned_header.clone()));
                }
            }
            Term::ForIn(t) => {
                let (a, c, b, ex) = *t;
                if b.borrow().id == header_id {
                    p.borrow_mut().term =
                        Some(Term::ForIn(Box::new((a, c, cloned_header.clone(), ex))));
                } else if ex.borrow().id == header_id {
                    p.borrow_mut().term =
                        Some(Term::ForIn(Box::new((a, c, b, cloned_header.clone()))));
                }
            }
            Term::ForNum(t) => {
                let (v, c, b, ex) = *t;
                if b.borrow().id == header_id {
                    p.borrow_mut().term =
                        Some(Term::ForNum(Box::new((v, c, cloned_header.clone(), ex))));
                } else if ex.borrow().id == header_id {
                    p.borrow_mut().term =
                        Some(Term::ForNum(Box::new((v, c, b, cloned_header.clone()))));
                }
            }
            _ => {}
        }
    }
    true
}

pub fn split_loop_reentry(cfg: &mut CFG, header_id: u64, body_ids: &HashSet<u64>) -> bool {
    if !body_ids.contains(&header_id) {
        return false;
    }
    cfg.compute_preds();
    let blocks: HashMap<u64, Block> = cfg
        .blocks()
        .iter()
        .map(|b| (b.borrow().id, b.clone()))
        .collect();
    let header = match blocks.get(&header_id) {
        Some(h) => h.clone(),
        None => return false,
    };
    let primary: Option<u64> = header
        .borrow()
        .preds
        .iter()
        .find(|p| !body_ids.contains(&p.borrow().id))
        .map(|p| p.borrow().id);
    let preds: Vec<Block> = header
        .borrow()
        .preds
        .iter()
        .filter(|p| {
            let pid = p.borrow().id;
            body_ids.contains(&pid) || Some(pid) != primary
        })
        .cloned()
        .collect();
    if preds.is_empty() {
        let blocks_all: HashMap<u64, Block> = cfg
            .blocks()
            .iter()
            .map(|b| (b.borrow().id, b.clone()))
            .collect();
        let mut clone_map: HashMap<u64, Block> = HashMap::new();
        for bid in body_ids {
            if blocks_all.contains_key(bid) {
                clone_map.insert(*bid, BlockData::new(Vec::new()));
            }
        }
        for bid in body_ids {
            let b = match blocks_all.get(bid) {
                Some(b) => b.clone(),
                None => return false,
            };
            let stats: Vec<Node> = b.borrow().stats.iter().map(fresh_copy).collect();
            let term = _remap_term(b.borrow().term.as_ref(), &clone_map);
            let c = match clone_map.get(bid) {
                Some(c) => c.clone(),
                None => return false,
            };
            let mut cd = c.borrow_mut();
            cd.stats = stats;
            cd.term = term;
        }
        let cloned_header = match clone_map.get(&header_id) {
            Some(h) => h.clone(),
            None => return false,
        };
        let all_preds: Vec<Block> = header.borrow().preds.iter().cloned().collect();
        if all_preds.is_empty() {
            return false;
        }
        for p in &all_preds {
            let pt = match p.borrow().term.clone() {
                Some(pt) => pt,
                None => continue,
            };
            match pt {
                Term::Jump(tb) => {
                    if tb.borrow().id == header_id {
                        p.borrow_mut().term = Some(Term::Jump(cloned_header.clone()));
                    }
                }
                Term::Cond(e, x, y) => {
                    if x.borrow().id == header_id {
                        p.borrow_mut().term = Some(Term::Cond(e, cloned_header.clone(), y));
                    } else if y.borrow().id == header_id {
                        p.borrow_mut().term = Some(Term::Cond(e, x, cloned_header.clone()));
                    }
                }
                Term::ForIn(t) => {
                    let (a, c, b, ex) = *t;
                    if b.borrow().id == header_id {
                        p.borrow_mut().term =
                            Some(Term::ForIn(Box::new((a, c, cloned_header.clone(), ex))));
                    } else if ex.borrow().id == header_id {
                        p.borrow_mut().term =
                            Some(Term::ForIn(Box::new((a, c, b, cloned_header.clone()))));
                    }
                }
                Term::ForNum(t) => {
                    let (v, c, b, ex) = *t;
                    if b.borrow().id == header_id {
                        p.borrow_mut().term =
                            Some(Term::ForNum(Box::new((v, c, cloned_header.clone(), ex))));
                    } else if ex.borrow().id == header_id {
                        p.borrow_mut().term =
                            Some(Term::ForNum(Box::new((v, c, b, cloned_header.clone()))));
                    }
                }
                _ => {}
            }
        }
        return true;
    }
    let stats: Vec<Node> = header.borrow().stats.iter().map(fresh_copy).collect();
    let term = header.borrow().term.clone();
    let clone = BlockData::new(Vec::new());
    {
        let mut cd = clone.borrow_mut();
        cd.stats = stats;
        cd.term = term;
    }
    for p in &preds {
        let pt = match p.borrow().term.clone() {
            Some(pt) => pt,
            None => continue,
        };
        match pt {
            Term::Jump(tb) => {
                if tb.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::Jump(clone.clone()));
                }
            }
            Term::Cond(e, x, y) => {
                if x.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::Cond(e, clone.clone(), y));
                } else if y.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::Cond(e, x, clone.clone()));
                }
            }
            Term::ForIn(t) => {
                let (a, c, b, ex) = *t;
                if b.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::ForIn(Box::new((a, c, clone.clone(), ex))));
                } else if ex.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::ForIn(Box::new((a, c, b, clone.clone()))));
                }
            }
            Term::ForNum(t) => {
                let (v, c, b, ex) = *t;
                if b.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::ForNum(Box::new((v, c, clone.clone(), ex))));
                } else if ex.borrow().id == header_id {
                    p.borrow_mut().term = Some(Term::ForNum(Box::new((v, c, b, clone.clone()))));
                }
            }
            _ => {}
        }
    }
    true
}

pub fn structure(f: &FuncRef) -> Result<Vec<Node>, StructError> {
    let mut cfg = match f.borrow().cfg.clone() {
        Some(c) => c,
        None => return Err(StructError::new("function has no cfg")),
    };
    let result: (Structurer, Vec<Node>);
    let mut tries = 0;
    let mut acyclic_retry = false;
    loop {
        let mut st = Structurer::new(cfg.clone());
        if hoist_exit_assignments(&mut st) {
            cfg.simplify();
            st = Structurer::new(cfg.clone());
        }
        match st.run() {
            Ok(body) => {
                result = (st, body);
                break;
            }
            Err(ex) => {
                let bid = match ex.block_id {
                    Some(b) => b,
                    None => return Err(ex),
                };
                if tries >= 400 {
                    return Err(ex);
                }
                if !acyclic_retry && ex.emission_limit {
                    acyclic_retry = true;
                    let mut exact = Structurer::new(cfg.clone());
                    if exact.use_acyclic_joins() {
                        match exact.run() {
                            Ok(body) => {
                                result = (exact, body);
                                break;
                            }
                            Err(_) => {}
                        }
                    }
                }
                let changed = match &ex.loop_body {
                    Some(body) => duplicate_loop(&mut cfg, bid, body),
                    None => tail_duplicate(&mut cfg, bid),
                };
                let changed = match &ex.loop_body {
                    Some(body) if !changed => split_loop_reentry(&mut cfg, bid, body),
                    _ => changed,
                };
                if !changed {
                    return Err(ex);
                }
                tries += 1;
                cfg.simplify();
            }
        }
    }
    let (mut st, mut body) = result;
    if st.emit_total > st.order.len() {
        let mut strict = Structurer::new(cfg.clone());
        strict.strict_joins = true;
        if let Ok(other) = strict.run() {
            if ast::walk_block(&other).len() < ast::walk_block(&body).len() {
                st = strict;
                body = other;
            }
        }
    }
    f.borrow_mut()
        .webvars
        .extend(st.restart_flags.iter().cloned());
    let mut lmap = st.loop_header_of.clone();
    let mut body = cleanup_with(body, &mut lmap);
    body = cleanup_with(body, &mut lmap);
    while body
        .last()
        .map(|b| matches!(&*b.k(), Kind::Return { exprs } if exprs.is_empty()))
        .unwrap_or(false)
    {
        body.pop();
    }
    {
        let mut fb = f.borrow_mut();
        fb.body = Some(body.clone());
        fb.cfg = Some(cfg);
    }
    store_loop_maps(f, &lmap, &st.loop_follow_of);
    Ok(body)
}

// Made by prostone - leakd.fr

thread_local! {
    static LOOP_MAPS: RefCell<HashMap<usize, (HashMap<u64, u64>, HashMap<u64, Option<u64>>)>> =
        RefCell::new(HashMap::new());
}

pub fn clear_loop_maps() {
    LOOP_MAPS.with(|m| m.borrow_mut().clear());
}

fn func_key(f: &FuncRef) -> usize {
    Rc::as_ptr(f) as usize
}

pub fn loop_header_of(f: &FuncRef) -> HashMap<u64, u64> {
    let key = func_key(f);
    LOOP_MAPS.with(|m| {
        m.borrow()
            .get(&key)
            .map(|x| x.0.clone())
            .unwrap_or_default()
    })
}

pub fn loop_follow_of(f: &FuncRef) -> HashMap<u64, Option<u64>> {
    let key = func_key(f);
    LOOP_MAPS.with(|m| {
        m.borrow()
            .get(&key)
            .map(|x| x.1.clone())
            .unwrap_or_default()
    })
}

fn store_loop_maps(f: &FuncRef, headers: &HashMap<u64, u64>, follows: &HashMap<u64, Option<u64>>) {
    let key = func_key(f);
    LOOP_MAPS.with(|m| {
        m.borrow_mut()
            .insert(key, (headers.clone(), follows.clone()));
    });
}

fn bump_var(out: &mut Vec<(Var, usize)>, v: &Var) {
    for (w, n) in out.iter_mut() {
        if same_var(w, v) {
            *n += 1;
            return;
        }
    }
    out.push((v.clone(), 1));
}

fn _var_refs(n: &Node, out: &mut Vec<(Var, usize)>) {
    for m in walk(n) {
        let k = m.k();
        if let Kind::Name { var: Some(v), .. } = &*k {
            bump_var(out, v);
        }
        match &*k {
            Kind::Function(fd) => {
                if let Some(pv) = &fd.pvars {
                    for v in pv {
                        bump_var(out, v);
                    }
                }
            }
            Kind::Local(l) => {
                if let Some(vs) = &l.vars {
                    for v in vs {
                        bump_var(out, v);
                    }
                }
            }
            Kind::NumFor(s) => {
                if let Some(vs) = &s.vars {
                    for v in vs {
                        bump_var(out, v);
                    }
                }
            }
            Kind::GenFor(s) => {
                if let Some(vs) = &s.vars {
                    for v in vs {
                        bump_var(out, v);
                    }
                }
            }
            Kind::LocalFunction(s) => {
                if let Some(vs) = &s.vars {
                    for v in vs {
                        bump_var(out, v);
                    }
                }
            }
            _ => {}
        }
    }
}

fn count_of(out: &[(Var, usize)], v: &Var) -> usize {
    out.iter()
        .find(|(w, _)| same_var(w, v))
        .map(|(_, n)| *n)
        .unwrap_or(0)
}

fn map_var_list(m: &Node, mapping: &[(Var, Var)]) {
    let lookup = |v: &Var| -> Var {
        mapping
            .iter()
            .find(|(a, _)| same_var(a, v))
            .map(|(_, w)| w.clone())
            .unwrap_or_else(|| v.clone())
    };
    match &mut *m.km() {
        Kind::Function(fd) => {
            if let Some(pv) = &mut fd.pvars {
                *pv = pv.iter().map(lookup).collect();
            }
        }
        Kind::Local(l) => {
            if let Some(vs) = &mut l.vars {
                *vs = vs.iter().map(lookup).collect();
            }
        }
        Kind::NumFor(s) => {
            if let Some(vs) = &mut s.vars {
                *vs = vs.iter().map(lookup).collect();
            }
        }
        Kind::GenFor(s) => {
            if let Some(vs) = &mut s.vars {
                *vs = vs.iter().map(lookup).collect();
            }
        }
        Kind::LocalFunction(s) => {
            if let Some(vs) = &mut s.vars {
                *vs = vs.iter().map(lookup).collect();
            }
        }
        _ => {}
    }
}

fn visit_child(c: &Node, seen: &mut HashSet<u64>, copies: &mut Vec<(Node, Node)>) -> Node {
    if seen.contains(&c.id) {
        let y = fresh_copy(c);
        for m in walk(&y) {
            seen.insert(m.id);
        }
        copies.push((c.clone(), y.clone()));
        y
    } else {
        visit_node(c, seen, copies);
        c.clone()
    }
}

fn visit_list(list: &mut Vec<Node>, seen: &mut HashSet<u64>, copies: &mut Vec<(Node, Node)>) {
    for i in (0..list.len()).rev() {
        let child = list[i].clone();
        list[i] = visit_child(&child, seen, copies);
    }
}

fn visit_node(n: &Node, seen: &mut HashSet<u64>, copies: &mut Vec<(Node, Node)>) {
    seen.insert(n.id);
    let mut k = n.km();
    match &mut *k {
        Kind::Function(f) => {
            visit_list(&mut f.body, seen, copies);
        }
        Kind::Table(fields) => {
            for crate::syntax::ast::Field(_, key, value) in fields.iter_mut().rev() {
                if let Some(k2) = key {
                    *k2 = visit_child(k2, seen, copies);
                }
                *value = visit_child(value, seen, copies);
            }
        }
        Kind::BinOp { left, right, .. } => {
            *right = visit_child(right, seen, copies);
            *left = visit_child(left, seen, copies);
        }
        Kind::UnOp { operand, .. } => {
            *operand = visit_child(operand, seen, copies);
        }
        Kind::Index { obj, key } => {
            *key = visit_child(key, seen, copies);
            *obj = visit_child(obj, seen, copies);
        }
        Kind::Call { func, args } => {
            for i in (0..args.len()).rev() {
                let a = args[i].clone();
                args[i] = visit_child(&a, seen, copies);
            }
            *func = visit_child(func, seen, copies);
        }
        Kind::Method(d) => {
            let d = &mut **d;
            for i in (0..d.args.len()).rev() {
                let a = d.args[i].clone();
                d.args[i] = visit_child(&a, seen, copies);
            }
            d.obj = visit_child(&d.obj, seen, copies);
        }
        Kind::Paren { expr } => {
            *expr = visit_child(expr, seen, copies);
        }
        Kind::IfExpr(d) => {
            let d = &mut **d;
            d.orelse = visit_child(&d.orelse, seen, copies);
            for i in (0..d.values.len()).rev() {
                let v = d.values[i].clone();
                d.values[i] = visit_child(&v, seen, copies);
            }
            for i in (0..d.conds.len()).rev() {
                let c = d.conds[i].clone();
                d.conds[i] = visit_child(&c, seen, copies);
            }
        }
        Kind::Local(l) => {
            visit_list(&mut l.exprs, seen, copies);
        }
        Kind::Assign { targets, exprs } => {
            let exprs = Rc::make_mut(exprs);
            for i in (0..exprs.len()).rev() {
                let e = exprs[i].clone();
                exprs[i] = visit_child(&e, seen, copies);
            }
            let targets = Rc::make_mut(targets);
            for i in (0..targets.len()).rev() {
                let t = targets[i].clone();
                targets[i] = visit_child(&t, seen, copies);
            }
        }
        Kind::CompoundAssign { target, expr, .. } => {
            *expr = visit_child(expr, seen, copies);
            *target = visit_child(target, seen, copies);
        }
        Kind::CallStat { call } => {
            *call = visit_child(call, seen, copies);
        }
        Kind::Do { body } => {
            visit_list(body, seen, copies);
        }
        Kind::While { cond, body } => {
            visit_list(body, seen, copies);
            *cond = visit_child(cond, seen, copies);
        }
        Kind::Repeat { body, cond } => {
            *cond = visit_child(cond, seen, copies);
            visit_list(body, seen, copies);
        }
        Kind::If(s) => {
            if let Some(o) = &mut s.orelse {
                visit_list(o, seen, copies);
            }
            for bi in (0..s.blocks.len()).rev() {
                visit_list(&mut s.blocks[bi], seen, copies);
            }
            for i in (0..s.tests.len()).rev() {
                let t = s.tests[i].clone();
                s.tests[i] = visit_child(&t, seen, copies);
            }
        }
        Kind::NumFor(s) => {
            visit_list(&mut s.body, seen, copies);
            if let Some(step) = &mut s.step {
                *step = visit_child(step, seen, copies);
            }
            s.stop = visit_child(&s.stop, seen, copies);
            s.start = visit_child(&s.start, seen, copies);
        }
        Kind::GenFor(s) => {
            visit_list(&mut s.body, seen, copies);
            for i in (0..s.exprs.len()).rev() {
                let e = s.exprs[i].clone();
                s.exprs[i] = visit_child(&e, seen, copies);
            }
        }
        Kind::FunctionStat { target, func, .. } => {
            *func = visit_child(func, seen, copies);
            *target = visit_child(target, seen, copies);
        }
        Kind::LocalFunction(s) => {
            let f = s.func.clone();
            s.func = visit_child(&f, seen, copies);
        }
        Kind::Return { exprs } => {
            for i in (0..exprs.len()).rev() {
                let e = exprs[i].clone();
                exprs[i] = visit_child(&e, seen, copies);
            }
        }
        Kind::MultiAssign { expr, .. } => {
            *expr = visit_child(expr, seen, copies);
        }
        Kind::SetListMulti { table, index, expr } => {
            *expr = visit_child(expr, seen, copies);
            *index = visit_child(index, seen, copies);
            *table = visit_child(table, seen, copies);
        }
        Kind::ClosureExpr(c) => {
            if let Some(func) = &mut c.func {
                *func = visit_child(func, seen, copies);
            }
        }
        _ => {}
    }
}

pub fn unshare(body: &mut Vec<Node>, f: Option<&FuncRef>) {
    let mut seen: HashSet<u64> = HashSet::new();
    let mut copies: Vec<(Node, Node)> = Vec::new();
    for i in (0..body.len()).rev() {
        let child = body[i].clone();
        body[i] = visit_child(&child, &mut seen, &mut copies);
    }
    let f = match f {
        Some(f) => f,
        None => return,
    };
    if copies.is_empty() {
        return;
    }
    let mut total: Vec<(Var, usize)> = Vec::new();
    for st in body.iter() {
        _var_refs(st, &mut total);
    }
    let (own, params): (HashSet<u64>, HashSet<u64>) = {
        let fb = f.borrow();
        (
            fb.webvars.iter().map(var_id).collect(),
            fb.params.iter().map(var_id).collect(),
        )
    };
    let own: HashSet<u64> = own.difference(&params).copied().collect();
    for (x, y) in copies.iter() {
        let mut rx: Vec<(Var, usize)> = Vec::new();
        _var_refs(x, &mut rx);
        let mut ry: Vec<(Var, usize)> = Vec::new();
        _var_refs(y, &mut ry);
        let mut mapping: Vec<(Var, Var)> = Vec::new();
        for (v, n) in &ry {
            let vid = var_id(v);
            let has_info = v.borrow().info.is_some();
            if own.contains(&vid) && count_of(&total, v) == *n + count_of(&rx, v) && has_info {
                let w = mkvar(&var_name(v), "local");
                w.borrow_mut().info = v.borrow().info.clone();
                {
                    let mut fb = f.borrow_mut();
                    fb.webvars.push(w.clone());
                }
                mapping.push((v.clone(), w));
            }
        }
        if mapping.is_empty() {
            continue;
        }
        for m in walk(y) {
            let old = if let Kind::Name { var: Some(v), .. } = &*m.k() {
                Some(v.clone())
            } else {
                None
            };
            if let Some(old) = old {
                let new = mapping
                    .iter()
                    .find(|(a, _)| same_var(a, &old))
                    .map(|(_, w)| w.clone());
                if let Some(new) = new {
                    if let Kind::Name { var, .. } = &mut *m.km() {
                        *var = Some(new);
                    }
                }
            }
            map_var_list(&m, &mapping);
        }
    }
}

// prostone @ leakd.fr
