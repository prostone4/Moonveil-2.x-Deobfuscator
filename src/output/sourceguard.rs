// leakd.fr - by prostone

use std::collections::{HashMap, HashSet};

use crate::common::py::Num;
use crate::ir::var::{var_id, Var};
use crate::syntax::ast::{same, Field, FieldKind, Kind, Node};

pub type BlockKey = usize;

pub fn block_key(stats: &[Node]) -> BlockKey {
    stats.as_ptr() as usize
}

pub type SameLineRanges = Vec<(BlockKey, Vec<(usize, usize)>)>;

pub fn same_line_for<'a>(ranges: &'a SameLineRanges, stats: &[Node]) -> &'a [(usize, usize)] {
    let key = block_key(stats);
    ranges
        .iter()
        .find(|(k, _)| *k == key)
        .map(|(_, v)| v.as_slice())
        .unwrap_or(&[])
}

pub fn same_line_total(ranges: &SameLineRanges) -> usize {
    ranges.iter().map(|(_, v)| v.len()).sum()
}

fn _unparen(expr: &Node) -> Node {
    let mut expr = expr.clone();
    loop {
        let inner = match &*expr.k() {
            Kind::Paren { expr } => expr.clone(),
            _ => break,
        };
        expr = inner;
    }
    expr
}

fn num_is(v: &Num, n: i128) -> bool {
    match *v {
        Num::Int(i) => i == n,
        Num::Float(f) => f == n as f64,
    }
}

struct BlockRef {
    key: BlockKey,
    stats: Vec<Node>,
}

fn _blocks(node: &Node) -> Vec<BlockRef> {
    let k = node.k();
    match &*k {
        Kind::If(s) => {
            let mut out = Vec::with_capacity(s.blocks.len() + 1);
            for b in &s.blocks {
                out.push(BlockRef {
                    key: block_key(b),
                    stats: b.clone(),
                });
            }
            if let Some(o) = &s.orelse {
                out.push(BlockRef {
                    key: block_key(o),
                    stats: o.clone(),
                });
            }
            out
        }
        Kind::Function(f) => {
            vec![BlockRef {
                key: block_key(&f.body),
                stats: f.body.clone(),
            }]
        }
        Kind::Do { body } => {
            vec![BlockRef {
                key: block_key(body),
                stats: body.clone(),
            }]
        }
        Kind::While { body, .. } | Kind::Repeat { body, .. } => {
            vec![BlockRef {
                key: block_key(&body[..]),
                stats: body.to_vec(),
            }]
        }
        Kind::NumFor(s) => {
            vec![BlockRef {
                key: block_key(&s.body),
                stats: s.body.clone(),
            }]
        }
        Kind::GenFor(s) => {
            vec![BlockRef {
                key: block_key(&s.body),
                stats: s.body.clone(),
            }]
        }
        _ => Vec::new(),
    }
}

pub struct Probes {
    pub nodes: Vec<Node>,
    pub paths: HashMap<u64, Vec<(BlockKey, usize)>>,
    pub lists: HashMap<BlockKey, Vec<Node>>,
    defs: HashMap<u64, Vec<(Option<Node>, i64)>>,
    invocations: HashMap<u64, HashSet<u64>>,
}

impl Probes {
    pub fn new(body: &[Node]) -> Probes {
        let mut probes = Probes {
            nodes: Vec::new(),
            paths: HashMap::new(),
            lists: HashMap::new(),
            defs: HashMap::new(),
            invocations: HashMap::new(),
        };
        probes.lists.insert(block_key(body), body.to_vec());
        probes._index(body);
        for node in probes.nodes.clone() {
            if let Kind::Call { func, .. } = &*node.k() {
                let func = probes.expand(func);
                probes
                    .invocations
                    .entry(func.id)
                    .or_default()
                    .insert(node.id);
            }
        }
        probes
    }

    fn _define(&mut self, var: Option<&Var>, expr: Option<&Node>, result: i64) {
        if let Some(var) = var {
            self.defs
                .entry(var_id(var))
                .or_default()
                .push((expr.cloned(), result));
        }
    }

    fn _bindings(&mut self, vars: &[Option<Var>], exprs: &[Node]) {
        for (index, var) in vars.iter().enumerate() {
            if exprs.is_empty() {
                continue;
            }
            let last = index.min(exprs.len() - 1);
            self._define(var.as_ref(), Some(&exprs[last]), (index - last + 1) as i64);
        }
    }

    fn _index(&mut self, body: &[Node]) {
        let root = block_key(body);
        let mut stack: Vec<(Node, Vec<(BlockKey, usize)>)> = Vec::new();
        for (index, node) in body.iter().enumerate().rev() {
            stack.push((node.clone(), vec![(root, index)]));
        }
        while let Some((node, path)) = stack.pop() {
            if self.paths.contains_key(&node.id) {
                continue;
            }
            self.paths.insert(node.id, path.clone());
            self.nodes.push(node.clone());
            {
                let k = node.k();
                match &*k {
                    Kind::Local(l) => {
                        let vars: Vec<Option<Var>> = l
                            .vars
                            .as_deref()
                            .unwrap_or(&[])
                            .iter()
                            .cloned()
                            .map(Some)
                            .collect();
                        self._bindings(&vars, &l.exprs);
                    }
                    Kind::Assign { targets, exprs } => {
                        let vars: Vec<Option<Var>> = targets
                            .iter()
                            .map(|target| match &*target.k() {
                                Kind::Name { var, .. } => var.clone(),
                                _ => None,
                            })
                            .collect();
                        self._bindings(&vars, exprs);
                    }
                    Kind::CompoundAssign { target, .. } => {
                        if let Kind::Name { var: Some(var), .. } = &*target.k() {
                            self._define(Some(var), None, 1);
                        }
                    }
                    Kind::FunctionStat { target, .. } => {
                        if let Kind::Name { var: Some(var), .. } = &*target.k() {
                            self._define(Some(var), None, 1);
                        }
                    }
                    Kind::LocalFunction(s) => {
                        for var in s.vars.as_deref().unwrap_or(&[]) {
                            self._define(Some(var), Some(&s.func), 1);
                        }
                    }
                    Kind::NumFor(s) => {
                        for var in s.vars.as_deref().unwrap_or(&[]) {
                            self._define(Some(var), None, 1);
                        }
                    }
                    Kind::GenFor(s) => {
                        for var in s.vars.as_deref().unwrap_or(&[]) {
                            self._define(Some(var), None, 1);
                        }
                    }
                    Kind::Function(f) => {
                        for var in f.pvars.as_deref().unwrap_or(&[]) {
                            self._define(Some(var), None, 1);
                        }
                    }
                    _ => {}
                }
            }

            let blocks = _blocks(&node);
            let nested: HashSet<u64> = blocks
                .iter()
                .flat_map(|block| block.stats.iter().map(|stat| stat.id))
                .collect();
            let children: Vec<Node> = {
                let k = node.k();
                match &*k {
                    Kind::ClosureExpr(c) => c.func.iter().cloned().collect(),
                    _ => k.children(),
                }
            };
            for child in children.iter().rev() {
                if !nested.contains(&child.id) {
                    stack.push((child.clone(), path.clone()));
                }
            }
            for block in blocks.iter().rev() {
                self.lists.insert(block.key, block.stats.clone());
                for index in (0..block.stats.len()).rev() {
                    let mut p = path.clone();
                    p.push((block.key, index));
                    stack.push((block.stats[index].clone(), p));
                }
            }
        }
    }

    pub fn expand(&self, expr: &Node) -> Node {
        let mut expr = _unparen(expr);
        let mut seen: HashSet<u64> = HashSet::new();
        loop {
            let var = match &*expr.k() {
                Kind::Name { var: Some(var), .. } => var.clone(),
                _ => break,
            };
            let vid = var_id(&var);
            if seen.contains(&vid) {
                break;
            }
            let definitions = match self.defs.get(&vid) {
                Some(definitions) => definitions,
                None => break,
            };
            if definitions.len() != 1 {
                break;
            }
            let (value, result) = &definitions[0];
            if value.is_none() || *result != 1 {
                break;
            }
            seen.insert(vid);
            expr = _unparen(value.as_ref().unwrap());
        }
        expr
    }

    pub fn named(&self, expr: &Node, name: &str) -> bool {
        let expr = self.expand(expr);
        if !name.contains('.') {
            return matches!(&*expr.k(), Kind::Name { name: n, var: None } if &**n == name);
        }
        let (library, member) = name.split_once('.').unwrap();
        let result = match &*expr.k() {
            Kind::Index { obj, key } => {
                if !self.named(obj, library) {
                    return false;
                }
                let key = self.expand(key);
                let is_member = matches!(&*key.k(), Kind::Str(s) if &**s == member);
                is_member
            }
            _ => false,
        };
        result
    }

    pub fn call(&self, expr: &Node, name: &str, arity: Option<usize>) -> Option<Node> {
        let expr = self.expand(expr);
        let ok = match &*expr.k() {
            Kind::Call { func, args } => {
                self.named(func, name) && arity.map_or(true, |arity| args.len() == arity)
            }
            _ => false,
        };
        if ok {
            Some(expr)
        } else {
            None
        }
    }

    fn _first_value(&self, expr: &Node) -> Option<Node> {
        let expr = self.expand(expr);
        let (func, args) = match &*expr.k() {
            Kind::Call { func, args } => (func.clone(), args.clone()),
            _ => return Some(expr.clone()),
        };
        if !(self.named(&func, "table.unpack") || self.named(&func, "unpack")) {
            return Some(expr);
        }
        if !(1..=3).contains(&args.len()) {
            return None;
        }
        let packed = self.call(&args[0], "table.pack", Some(1))?;
        if args.len() >= 2 {
            let start = self.expand(&args[1]);
            if !matches!(&*start.k(), Kind::Number(value) if num_is(&value.to_num(), 1)) {
                return None;
            }
        }
        if args.len() == 3 {
            let end = self.expand(&args[2]);
            let ok = match &*end.k() {
                Kind::Number(value) => num_is(&value.to_num(), 1),
                Kind::Index { obj, key } => {
                    let obj = self.expand(obj);
                    let key = self.expand(key);
                    same(&obj, &packed) && matches!(&*key.k(), Kind::Str(s) if &**s == "n")
                }
                _ => false,
            };
            if !ok {
                return None;
            }
        }
        let packed_args = match &*packed.k() {
            Kind::Call { args, .. } => args.clone(),
            _ => return None,
        };
        Some(self.expand(&packed_args[0]))
    }

    fn _producer(&self, expr: &Node) -> Option<Node> {
        let expr = self.expand(expr);
        let (obj, key) = match &*expr.k() {
            Kind::Index { obj, key } => (obj.clone(), key.clone()),
            _ => return None,
        };
        let key = self.expand(&key);
        let captured = self.expand(&obj);
        if !matches!(&*key.k(), Kind::Number(value) if num_is(&value.to_num(), 2)) {
            return None;
        }
        let captured_k = captured.k();
        let fields = match &*captured_k {
            Kind::Table(fields) => fields,
            _ => return None,
        };
        if fields.len() != 1 {
            return None;
        }
        let Field(kind, _, value) = &fields[0];
        if *kind != FieldKind::Pos {
            return None;
        }
        let producer = self.call(value, "pcall", None)?;
        let producer_args = match &*producer.k() {
            Kind::Call { args, .. } if !args.is_empty() => args.clone(),
            _ => return None,
        };
        let mut callback = _unparen(&producer_args[0]);
        let closure_func = match &*callback.k() {
            Kind::ClosureExpr(c) => Some(c.func.clone()),
            _ => None,
        };
        if let Some(func) = closure_func {
            callback = func?;
        }
        let body = match &*callback.k() {
            Kind::Function(f) => f.body.clone(),
            _ => return None,
        };
        let mut stack = body;
        while let Some(node) = stack.pop() {
            let mut arithmetic = false;
            {
                let k = node.k();
                if let Kind::BinOp { op, .. } = &*k {
                    arithmetic = matches!(op.as_str(), "+" | "-" | "*" | "/" | "//" | "%" | "^");
                }
                if !arithmetic && !matches!(&*k, Kind::Function(_) | Kind::ClosureExpr(_)) {
                    stack.extend(k.children());
                }
            }
            if arithmetic {
                return Some(producer);
            }
        }
        None
    }

    pub fn projection(&self, expr: &Node) -> Option<Node> {
        let expr = _unparen(expr);
        if !matches!(&*expr.k(), Kind::Name { var: Some(_), .. }) {
            return None;
        }
        let number = self.call(&expr, "tonumber", Some(1))?;
        let number_args = match &*number.k() {
            Kind::Call { args, .. } => args.clone(),
            _ => return None,
        };
        let invocation = self._first_value(&number_args[0])?;
        let (invocation_func, invocation_args) = match &*invocation.k() {
            Kind::Call { func, args } => (func.clone(), args.clone()),
            _ => return None,
        };
        if !invocation_args.is_empty() {
            return None;
        }
        let iterator = self.call(&invocation_func, "string.gmatch", Some(2))?;
        let invocations = match self.invocations.get(&iterator.id) {
            Some(invocations) => invocations,
            None => return None,
        };
        if invocations.len() != 1 || !invocations.contains(&invocation.id) {
            return None;
        }
        let iterator_args = match &*iterator.k() {
            Kind::Call { args, .. } => args.clone(),
            _ => return None,
        };
        let pattern = self.expand(&iterator_args[1]);
        if !matches!(&*pattern.k(), Kind::Str(s) if &**s == ":(%d*):") {
            return None;
        }
        let text = self.call(&iterator_args[0], "tostring", Some(1))?;
        let text_args = match &*text.k() {
            Kind::Call { args, .. } => args.clone(),
            _ => return None,
        };
        self._producer(&text_args[0])
    }

    pub fn interval(&self, first: &Node, second: &Node) -> Option<(BlockKey, usize, usize)> {
        let a = self.paths.get(&first.id)?;
        let b = self.paths.get(&second.id)?;
        let mut common = None;
        for ((a_list, a_index), (b_list, b_index)) in a.iter().zip(b.iter()) {
            if a_list != b_list {
                break;
            }
            common = Some((
                *a_list,
                (*a_index).min(*b_index),
                (*a_index).max(*b_index) + 1,
            ));
            if a_index != b_index {
                break;
            }
        }
        common
    }
}

pub fn same_line_ranges(body: &[Node]) -> SameLineRanges {
    let probes = Probes::new(body);
    let mut ranges: SameLineRanges = Vec::new();
    for node in &probes.nodes {
        let (op, left, right) = match &*node.k() {
            Kind::BinOp { op, left, right } => (*op, left.clone(), right.clone()),
            _ => continue,
        };
        if op != "==" && op != "~=" {
            continue;
        }
        let first = match probes.projection(&left) {
            Some(first) => first,
            None => continue,
        };
        let second = match probes.projection(&right) {
            Some(second) => second,
            None => continue,
        };
        if same(&first, &second) {
            continue;
        }
        if let Some((block, start, end)) = probes.interval(&first, &second) {
            if let Some(entry) = ranges.iter_mut().find(|(k, _)| *k == block) {
                entry.1.push((start, end));
            } else {
                ranges.push((block, vec![(start, end)]));
            }
        }
    }
    for (_, intervals) in ranges.iter_mut() {
        intervals.sort_unstable();
        intervals.dedup();
        let mut merged: Vec<(usize, usize)> = Vec::new();
        for &(start, end) in intervals.iter() {
            if let Some(last) = merged.last_mut() {
                if start <= last.1 {
                    last.1 = last.1.max(end);
                    continue;
                }
            }
            merged.push((start, end));
        }
        *intervals = merged;
    }
    ranges
}

// prostone - leakd.fr
