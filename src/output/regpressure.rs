// by prostone

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::py::Int128;
use crate::common::py::Num;
use crate::decompile::decomp_util::stat_exprs;
use crate::ir::var::{mkvar, var_id, var_name, Var};
use crate::syntax::ast::{
    walk_block, Assign, ClosureExpr, Do, Field, FieldKind, FunctionStat, Index, Kind, Local, Name,
    Nil, Node, NumFor, Number, Table,
};

pub const LIMIT: usize = 195;
pub const GROUP: usize = 40;
pub const WINDOW: usize = 25;
pub const REGISTERS: usize = 200;

pub const COLLAPSE_MIN: usize = 8;

type VarSet = HashSet<u64>;

fn decls(st: &Node) -> Vec<Var> {
    match &*st.k() {
        Kind::Local(l) => l.vars.clone().unwrap_or_default(),
        Kind::LocalFunction(s) => s.vars.clone().unwrap_or_default(),
        _ => Vec::new(),
    }
}

fn decl_count(st: &Node) -> usize {
    match &*st.k() {
        Kind::Local(l) => l.vars.as_ref().map_or(0, |v| v.len()),
        Kind::LocalFunction(s) => s.vars.as_ref().map_or(0, |v| v.len()),
        _ => 0,
    }
}

fn hoistable(st: &Node) -> bool {
    match &*st.k() {
        Kind::Local(l) => match &l.attribs {
            None => true,
            Some(a) => !a
                .iter()
                .any(|x| x.as_ref().map_or(false, |s| !s.is_empty())),
        },
        Kind::LocalFunction(_) => true,
        _ => false,
    }
}

fn local_with_vars(
    names: Vec<String>,
    exprs: Vec<Node>,
    attribs: Option<Vec<Option<String>>>,
    vars: Vec<Var>,
) -> Node {
    let n = Local(names, exprs, attribs);
    if let Kind::Local(l) = &mut *n.km() {
        l.vars = Some(vars);
    }
    n
}

fn undeclare(st: &Node) -> Option<Node> {
    match &*st.k() {
        Kind::LocalFunction(s) => {
            let v = s.vars.as_ref().and_then(|v| v.first()).cloned();
            Some(FunctionStat(Name(&s.name, v), s.func.clone(), false))
        }
        Kind::Local(l) => {
            if l.exprs.is_empty() {
                return None;
            }
            let vars = l.vars.clone().unwrap_or_default();
            let targets: Vec<Node> = l
                .names
                .iter()
                .zip(vars.iter())
                .map(|(n, v)| Name(n, Some(v.clone())))
                .collect();
            Some(Assign(targets, l.exprs.clone()))
        }
        _ => None,
    }
}

#[derive(Clone)]
enum BlockRef {
    Root,
    Body(Node),
    IfBlock(Node, usize),
    IfOrelse(Node),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ListKey {
    Root,
    Body(u64),
    IfBlock(u64, usize),
    IfOrelse(u64),
}

impl BlockRef {
    fn key(&self) -> ListKey {
        match self {
            BlockRef::Root => ListKey::Root,
            BlockRef::Body(n) => ListKey::Body(n.id),
            BlockRef::IfBlock(n, i) => ListKey::IfBlock(n.id, *i),
            BlockRef::IfOrelse(n) => ListKey::IfOrelse(n.id),
        }
    }

    fn get(&self, root: &[Node]) -> Vec<Node> {
        match self {
            BlockRef::Root => root.to_vec(),
            BlockRef::Body(n) => match &*n.k() {
                Kind::While { body, .. } => body.as_ref().clone(),
                Kind::Repeat { body, .. } => body.as_ref().clone(),
                Kind::Do { body } => body.clone(),
                Kind::NumFor(s) => s.body.clone(),
                Kind::GenFor(s) => s.body.clone(),
                Kind::Function(f) => f.body.clone(),
                _ => Vec::new(),
            },
            BlockRef::IfBlock(n, i) => match &*n.k() {
                Kind::If(s) => s.blocks.get(*i).cloned().unwrap_or_default(),
                _ => Vec::new(),
            },
            BlockRef::IfOrelse(n) => match &*n.k() {
                Kind::If(s) => s.orelse.clone().unwrap_or_default(),
                _ => Vec::new(),
            },
        }
    }

    fn set(&self, root: &mut Vec<Node>, v: Vec<Node>) {
        match self {
            BlockRef::Root => *root = v,
            BlockRef::Body(n) => match &mut *n.km() {
                Kind::While { body, .. } => *body = Box::new(v),
                Kind::Repeat { body, .. } => *body = Box::new(v),
                Kind::Do { body } => *body = v,
                Kind::NumFor(s) => s.body = v,
                Kind::GenFor(s) => s.body = v,
                Kind::Function(f) => f.body = v,
                _ => {}
            },
            BlockRef::IfBlock(n, i) => {
                if let Kind::If(s) = &mut *n.km() {
                    if *i < s.blocks.len() {
                        s.blocks[*i] = v;
                    }
                }
            }
            BlockRef::IfOrelse(n) => {
                if let Kind::If(s) = &mut *n.km() {
                    s.orelse = Some(v);
                }
            }
        }
    }
}

fn children_of(st: &Node) -> Vec<(BlockRef, usize)> {
    match &*st.k() {
        Kind::If(s) => {
            let mut out: Vec<(BlockRef, usize)> = (0..s.blocks.len())
                .map(|i| (BlockRef::IfBlock(st.clone(), i), 0))
                .collect();
            if let Some(o) = &s.orelse {
                if !o.is_empty() {
                    out.push((BlockRef::IfOrelse(st.clone()), 0));
                }
            }
            out
        }
        Kind::While { .. } | Kind::Repeat { .. } | Kind::Do { .. } => {
            vec![(BlockRef::Body(st.clone()), 0)]
        }
        Kind::NumFor(_) => vec![(BlockRef::Body(st.clone()), 4)],
        Kind::GenFor(s) => vec![(BlockRef::Body(st.clone()), 3 + s.names.len())],
        _ => Vec::new(),
    }
}

fn child_blocks(st: &Node) -> Vec<Vec<Node>> {
    children_of(st).iter().map(|(b, _)| b.get(&[])).collect()
}

fn is_stat(n: &Node) -> bool {
    matches!(
        &*n.k(),
        Kind::Local(_)
            | Kind::Assign { .. }
            | Kind::CompoundAssign { .. }
            | Kind::CallStat { .. }
            | Kind::Do { .. }
            | Kind::While { .. }
            | Kind::Repeat { .. }
            | Kind::If(_)
            | Kind::NumFor(_)
            | Kind::GenFor(_)
            | Kind::FunctionStat { .. }
            | Kind::LocalFunction(_)
            | Kind::Return { .. }
            | Kind::Break
            | Kind::Continue
            | Kind::Goto { .. }
            | Kind::Label { .. }
            | Kind::Comment { .. }
            | Kind::MultiAssign { .. }
            | Kind::SetListMulti { .. }
            | Kind::Close { .. }
    )
}

fn walk_refs(st: &Node) -> VarSet {
    let mut out = VarSet::new();
    for n in crate::syntax::ast::walk(st) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            out.insert(var_id(v));
        }
    }
    out
}

fn stat_reads(st: &Node) -> Vec<Node> {
    let mut out = stat_exprs(st);
    match &*st.k() {
        Kind::Assign { targets, .. } => {
            for tg in targets.iter() {
                if matches!(&*tg.k(), Kind::Name { .. }) {
                    out.push(tg.clone());
                }
            }
        }
        Kind::CompoundAssign { target, .. } => {
            if matches!(&*target.k(), Kind::Name { .. }) {
                out.push(target.clone());
            }
        }
        Kind::FunctionStat { target, .. } => {
            if matches!(&*target.k(), Kind::Name { .. }) {
                out.push(target.clone());
            }
        }
        _ => {}
    }
    out
}

fn st_ref_children(n: &Node) -> Vec<Node> {
    match &*n.k() {
        Kind::Do { .. } | Kind::Close { .. } | Kind::MultiRef { .. } | Kind::SelectN { .. } => {
            Vec::new()
        }
        Kind::While { cond, .. } => vec![cond.clone()],
        Kind::Repeat { cond, .. } => vec![cond.clone()],
        Kind::NumFor(s) => {
            let mut out = vec![s.start.clone(), s.stop.clone()];
            if let Some(step) = &s.step {
                out.push(step.clone());
            }
            out
        }
        Kind::GenFor(s) => s.exprs.clone(),
        Kind::Local(l) => l.exprs.clone(),
        Kind::Table(fields) => {
            let mut out = Vec::new();
            for Field(_, k, v) in fields {
                if let Some(k) = k {
                    out.push(k.clone());
                }
                out.push(v.clone());
            }
            out
        }
        _ => n.k().children(),
    }
}

fn collect_field_nodes(n: &Node) -> Vec<Node> {
    let mut out = Vec::new();
    match &*n.k() {
        Kind::BinOp { left, right, .. } => {
            out.push(left.clone());
            out.push(right.clone());
        }
        Kind::UnOp { operand, .. } => out.push(operand.clone()),
        Kind::Index { obj, key } => {
            out.push(obj.clone());
            out.push(key.clone());
        }
        Kind::Call { func, .. } => out.push(func.clone()),
        Kind::Method(d) => out.push(d.obj.clone()),
        Kind::Paren { expr } => out.push(expr.clone()),
        Kind::IfExpr(d) => out.push(d.orelse.clone()),
        Kind::CompoundAssign { target, expr, .. } => {
            out.push(target.clone());
            out.push(expr.clone());
        }
        Kind::CallStat { call } => out.push(call.clone()),
        Kind::While { cond, .. } => out.push(cond.clone()),
        Kind::Repeat { cond, .. } => out.push(cond.clone()),
        Kind::NumFor(s) => {
            out.push(s.start.clone());
            out.push(s.stop.clone());
            if let Some(step) = &s.step {
                out.push(step.clone());
            }
        }
        Kind::FunctionStat { target, func, .. } => {
            out.push(target.clone());
            out.push(func.clone());
        }
        Kind::LocalFunction(s) => out.push(s.func.clone()),
        Kind::MultiAssign { expr, .. } => out.push(expr.clone()),
        Kind::SetListMulti { table, index, expr } => {
            out.push(table.clone());
            out.push(index.clone());
            out.push(expr.clone());
        }
        _ => {}
    }
    out
}

#[derive(Default)]
struct Builder {
    seen: HashSet<ListKey>,
    lists: Vec<(ListKey, Vec<Node>)>,
    list_memo: HashMap<ListKey, VarSet>,
    st_memo: HashMap<u64, VarSet>,
}

impl Builder {
    fn collect(&mut self, key: ListKey, stats: Vec<Node>) {
        if self.seen.contains(&key) {
            return;
        }
        self.seen.insert(key);
        self.lists.push((key, stats.clone()));
        for st in &stats {
            for (br, _) in children_of(st) {
                self.collect(br.key(), br.get(&[]));
            }
            let mut stack: Vec<Node> = stat_reads(st);
            while let Some(x) = stack.pop() {
                if is_stat(&x) {
                    continue;
                }
                match &*x.k() {
                    Kind::Function(f) => {
                        self.collect(ListKey::Body(x.id), f.body.clone());
                        continue;
                    }
                    Kind::ClosureExpr(c) => {
                        if let Some(func) = &c.func {
                            let body = match &*func.k() {
                                Kind::Function(f) => f.body.clone(),
                                _ => Vec::new(),
                            };
                            self.collect(ListKey::Body(func.id), body);
                        }
                        continue;
                    }
                    _ => {}
                }
                for c in collect_field_nodes(&x) {
                    stack.push(c);
                }
            }
        }
    }

    fn list_refs(&mut self, key: ListKey, stats: &[Node]) -> VarSet {
        if let Some(hit) = self.list_memo.get(&key) {
            return hit.clone();
        }
        self.list_memo.insert(key, VarSet::new());
        let mut out = VarSet::new();
        for st in stats {
            let r = self.st_refs(st);
            out.extend(r);
        }
        self.list_memo.insert(key, out.clone());
        out
    }

    fn st_refs(&mut self, st: &Node) -> VarSet {
        if let Some(hit) = self.st_memo.get(&st.id) {
            return hit.clone();
        }
        let mut out = VarSet::new();
        let mut stack: Vec<Node> = stat_reads(st);
        while let Some(x) = stack.pop() {
            if is_stat(&x) {
                continue;
            }
            match &*x.k() {
                Kind::Function(f) => {
                    let r = self.list_refs(ListKey::Body(x.id), &f.body);
                    out.extend(r);
                    continue;
                }
                Kind::ClosureExpr(c) => {
                    if let Some(func) = &c.func {
                        let body = match &*func.k() {
                            Kind::Function(f) => f.body.clone(),
                            _ => Vec::new(),
                        };
                        let r = self.list_refs(ListKey::Body(func.id), &body);
                        out.extend(r);
                    }
                    continue;
                }
                Kind::Name { var, .. } => {
                    if let Some(v) = var {
                        out.insert(var_id(v));
                    }
                    continue;
                }
                _ => {}
            }
            for c in st_ref_children(&x) {
                stack.push(c);
            }
        }
        for (br, _) in children_of(st) {
            let stats = br.get(&[]);
            let r = self.list_refs(br.key(), &stats);
            out.extend(r);
        }
        self.st_memo.insert(st.id, out.clone());
        out
    }
}

// Powered by LeakD

struct RefsCtx {
    built: HashMap<u64, VarSet>,
    lazy: HashMap<u64, VarSet>,
}

impl RefsCtx {
    fn new(body: &[Node]) -> RefsCtx {
        let mut b = Builder::default();
        b.collect(ListKey::Root, body.to_vec());
        let mut built = HashMap::new();
        let lists = std::mem::take(&mut b.lists);
        for (_, stats) in lists.into_iter().rev() {
            for st in &stats {
                let r = b.st_refs(st);
                built.insert(st.id, r);
            }
        }
        RefsCtx {
            built,
            lazy: HashMap::new(),
        }
    }

    fn refs(&mut self, st: &Node) -> VarSet {
        if let Some(hit) = self.built.get(&st.id) {
            return hit.clone();
        }
        if let Some(hit) = self.lazy.get(&st.id) {
            return hit.clone();
        }
        let r = walk_refs(st);
        self.lazy.insert(st.id, r.clone());
        r
    }
}

struct NeedFrame {
    stats: Vec<Node>,
    extras: Vec<Vec<usize>>,
    children: Vec<Vec<Node>>,
    next: usize,
    got: Vec<usize>,
}

fn make_need_frame(stats: &[Node]) -> NeedFrame {
    let mut extras = Vec::new();
    let mut children = Vec::new();
    for st in stats {
        let mut ex = Vec::new();
        for (br, extra) in children_of(st) {
            ex.push(extra);
            children.push(br.get(&[]));
        }
        extras.push(ex);
    }
    NeedFrame {
        stats: stats.to_vec(),
        extras,
        children,
        next: 0,
        got: Vec::new(),
    }
}

fn need0(stats: &[Node]) -> usize {
    let mut stack: Vec<NeedFrame> = vec![make_need_frame(stats)];
    let mut pending: Option<usize> = None;
    loop {
        if let Some(v) = pending.take() {
            if let Some(top) = stack.last_mut() {
                top.got.push(v);
            }
        }
        let f = stack.last_mut().expect("need frame");
        if f.next < f.children.len() {
            let child = f.children[f.next].clone();
            f.next += 1;
            stack.push(make_need_frame(&child));
            continue;
        }
        let f = stack.pop().unwrap();
        let mut cum = 0usize;
        let mut best = 0usize;
        let mut ci = 0usize;
        for (i, st) in f.stats.iter().enumerate() {
            for extra in &f.extras[i] {
                best = best.max(cum + f.got[ci] + *extra);
                ci += 1;
            }
            cum += decl_count(st);
            best = best.max(cum);
        }
        if stack.is_empty() {
            return best;
        }
        pending = Some(best);
    }
}

fn need(stats: &[Node], base: usize) -> usize {
    need0(stats) + base
}

fn group(stats: &[Node], ctx: &mut RefsCtx) -> Option<Vec<Node>> {
    let n = stats.len();
    let mut last: HashMap<u64, usize> = HashMap::new();
    let refs: Vec<VarSet> = stats.iter().map(|st| ctx.refs(st)).collect();
    for (i, st) in stats.iter().enumerate() {
        for v in decls(st) {
            last.insert(var_id(&v), i);
        }
    }
    for i in 0..n {
        for v in &refs[i] {
            if let Some(l) = last.get(v).copied() {
                if l < i {
                    last.insert(*v, i);
                }
            }
        }
    }
    let mut out: Vec<Node> = Vec::new();
    let mut any_hoisted = false;
    let mut a = 0usize;
    while a < n {
        let mut count = 0usize;
        let mut j = a;
        while j < n && count < GROUP {
            count += decl_count(&stats[j]);
            j += 1;
        }
        if count < GROUP {
            out.extend(stats[a..].iter().cloned());
            break;
        }
        let mut best: Option<((usize, usize), usize, Vec<Var>)> = None;
        let end = n.min(j - 1 + WINDOW);
        for c in (j - 1)..end {
            let mut esc: Vec<Var> = Vec::new();
            for i in a..=c {
                for v in decls(&stats[i]) {
                    if last.get(&var_id(&v)).copied().unwrap_or(0) > c {
                        esc.push(v);
                    }
                }
            }
            let loc: usize = (a..=c).map(|i| decl_count(&stats[i])).sum::<usize>() - esc.len();
            if loc == 0 {
                continue;
            }
            let key = (esc.len(), c);
            if best.as_ref().map_or(true, |b| key < b.0) {
                best = Some((key, c, esc));
            }
        }
        let (_, c, esc) = match best {
            Some(b) => b,
            None => {
                out.extend(stats[a..j].iter().cloned());
                a = j;
                continue;
            }
        };
        let escset: VarSet = esc.iter().map(var_id).collect();
        let mut body: Vec<Node> = Vec::new();
        let mut hoisted: Vec<Var> = Vec::new();
        let mut ok = true;
        for st in &stats[a..=c] {
            let vs = decls(st);
            if !vs.is_empty() && vs.iter().any(|v| escset.contains(&var_id(v))) {
                if !hoistable(st) {
                    ok = false;
                    break;
                }
                hoisted.extend(vs.iter().cloned());
                if let Some(rep) = undeclare(st) {
                    body.push(rep);
                }
            } else {
                body.push(st.clone());
            }
        }
        if !ok {
            out.extend(stats[a..=c].iter().cloned());
        } else {
            if !hoisted.is_empty() {
                any_hoisted = true;
                let names = hoisted.iter().map(|v| var_name(v)).collect();
                out.push(local_with_vars(names, Vec::new(), None, hoisted));
            }
            out.push(Do(body));
        }
        a = c + 1;
    }
    if any_hoisted {
        Some(out)
    } else {
        None
    }
}

fn relieve_lists(root: &mut Vec<Node>, base: usize, ctx: &mut RefsCtx) {
    let mut work: Vec<(BlockRef, usize)> = vec![(BlockRef::Root, base)];
    while let Some((br, b)) = work.pop() {
        let stats = br.get(&*root);
        let need_before = need(&stats, b);
        if need_before <= LIMIT {
            continue;
        }
        let total: usize = stats.iter().map(decl_count).sum();
        if b + total > LIMIT {
            if let Some(grouped) = group(&stats, ctx) {
                let original = stats.clone();
                br.set(root, grouped);
                if need(&br.get(&*root), b) >= need_before {
                    br.set(root, original);
                }
            }
        }
        let stats = br.get(&*root);
        let mut cum = b;
        let mut children: Vec<(BlockRef, usize)> = Vec::new();
        for st in &stats {
            for (blk, extra) in children_of(st) {
                children.push((blk, cum + extra));
            }
            cum += decl_count(st);
        }
        work.extend(children);
    }
}

fn num_as_key_int(n: &Num) -> Option<i128> {
    match n {
        Num::Int(i) => Some((*i).to_i128()),
        Num::Float(f) => {
            if f.is_finite() && f.fract() == 0.0 {
                Some(*f as i128)
            } else {
                None
            }
        }
    }
}

fn opt_var_same(a: &Option<Var>, b: &Option<Var>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => Rc::ptr_eq(x, y),
        _ => false,
    }
}

fn nil_clear_loop(targets: &[Node]) -> Option<Node> {
    if targets.len() < COLLAPSE_MIN {
        return None;
    }
    let mut base_name = String::new();
    let mut base_var: Option<Var> = None;
    let mut start: i128 = 0;
    for (i, tg) in targets.iter().enumerate() {
        let (obj, key) = match &*tg.k() {
            Kind::Index { obj, key } => (obj.clone(), key.clone()),
            _ => return None,
        };
        let (name, var) = match &*obj.k() {
            Kind::Name { name, var } => (name.to_string(), var.clone()),
            _ => return None,
        };
        let k = match &*key.k() {
            Kind::Number(n) => match num_as_key_int(&n.to_num()) {
                Some(k) => k,
                None => return None,
            },
            _ => return None,
        };
        if i == 0 {
            base_name = name;
            base_var = var;
            start = k;
        } else if name != base_name || !opt_var_same(&var, &base_var) || k != start + i as i128 {
            return None;
        }
    }
    let iv = mkvar("index", "for");
    let iv_name = var_name(&iv);
    let body = vec![Assign(
        vec![Index(
            Name(&base_name, base_var),
            Name(&iv_name, Some(iv.clone())),
        )],
        vec![Nil()],
    )];
    let node = NumFor(
        &iv_name,
        Number(Num::Int(Int128::from_i128(start))),
        Number(Num::Int(Int128::from_i128(
            start + targets.len() as i128 - 1,
        ))),
        None,
        body,
    );
    if let Kind::NumFor(s) = &mut *node.km() {
        s.vars = Some(vec![iv]);
    }
    Some(node)
}

fn single_nil_clear(st: &Node) -> Option<Node> {
    match &*st.k() {
        Kind::Assign { targets, exprs } => {
            if targets.len() == 1 && exprs.len() == 1 && matches!(&*exprs[0].k(), Kind::Nil) {
                Some(targets[0].clone())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn expand_all_nil(st: &Node) -> Option<Vec<Node>> {
    match &*st.k() {
        Kind::Assign { targets, exprs } => {
            if targets.len() < COLLAPSE_MIN {
                return None;
            }
            if exprs.iter().any(|e| !matches!(&*e.k(), Kind::Nil)) {
                return None;
            }
            Some(
                targets
                    .iter()
                    .map(|tg| Assign(vec![tg.clone()], vec![Nil()]))
                    .collect(),
            )
        }
        _ => None,
    }
}

fn flush_run(out: &mut Vec<Node>, run: Vec<(Node, Node)>) {
    let targets: Vec<Node> = run.iter().map(|(_, k)| k.clone()).collect();
    match nil_clear_loop(&targets) {
        Some(loop_node) => out.push(loop_node),
        None => out.extend(run.into_iter().map(|(st, _)| st)),
    }
}

fn collapse_nil_runs(stats: Vec<Node>) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::new();
    let mut run: Vec<(Node, Node)> = Vec::new();
    for st in stats {
        if let Some(expanded) = expand_all_nil(&st) {
            for part in expanded {
                if let Some(key) = single_nil_clear(&part) {
                    run.push((part, key));
                }
            }
            continue;
        }
        if let Some(key) = single_nil_clear(&st) {
            run.push((st, key));
            continue;
        }
        if !run.is_empty() {
            flush_run(&mut out, std::mem::take(&mut run));
        }
        for br in children_of(&st)
            .iter()
            .map(|(b, _)| b.clone())
            .collect::<Vec<_>>()
        {
            let new = collapse_nil_runs(br.get(&[]));
            let mut scratch: Vec<Node> = Vec::new();
            br.set(&mut scratch, new);
        }
        out.push(st);
    }
    if !run.is_empty() {
        flush_run(&mut out, run);
    }
    out
}

fn split_nil_assign(st: &Node) -> Option<Vec<Node>> {
    match &*st.k() {
        Kind::Assign { targets, exprs } => {
            if targets.len() <= REGISTERS {
                return None;
            }
            if exprs.iter().any(|e| !matches!(&*e.k(), Kind::Nil)) {
                return None;
            }
            Some(
                targets
                    .iter()
                    .map(|tg| Assign(vec![tg.clone()], vec![Nil()]))
                    .collect(),
            )
        }
        _ => None,
    }
}

// LeakD deobfuscator - leakd.fr

fn split_wide_assigns(stats: Vec<Node>) -> Vec<Node> {
    let mut out: Vec<Node> = Vec::new();
    for st in stats {
        if let Some(split) = split_nil_assign(&st) {
            out.extend(collapse_nil_runs(split));
            continue;
        }
        for br in children_of(&st)
            .iter()
            .map(|(b, _)| b.clone())
            .collect::<Vec<_>>()
        {
            let new = split_wide_assigns(br.get(&[]));
            let mut scratch: Vec<Node> = Vec::new();
            br.set(&mut scratch, new);
        }
        out.push(st);
    }
    out
}

fn is_loop(st: &Node) -> bool {
    matches!(
        &*st.k(),
        Kind::While { .. } | Kind::Repeat { .. } | Kind::NumFor(_) | Kind::GenFor(_)
    )
}

fn own_stats(stats: &[Node]) -> Vec<(Node, bool)> {
    struct Frame {
        stats: Vec<Node>,
        idx: usize,
        in_loop: bool,
    }
    let mut out = Vec::new();
    let mut stack = vec![Frame {
        stats: stats.to_vec(),
        idx: 0,
        in_loop: false,
    }];
    while let Some(top) = stack.last_mut() {
        if top.idx >= top.stats.len() {
            stack.pop();
            continue;
        }
        let st = top.stats[top.idx].clone();
        top.idx += 1;
        let in_loop = top.in_loop;
        out.push((st.clone(), in_loop));
        let child_loop = in_loop || is_loop(&st);
        for blk in child_blocks(&st).into_iter().rev() {
            stack.push(Frame {
                stats: blk,
                idx: 0,
                in_loop: child_loop,
            });
        }
    }
    out
}

fn captured(body: &[Node]) -> VarSet {
    let mut out = VarSet::new();
    for n in walk_block(body) {
        if let Kind::Function(f) = &*n.k() {
            for m in walk_block(&f.body) {
                if let Kind::Name { var: Some(v), .. } = &*m.k() {
                    out.insert(var_id(v));
                }
            }
        }
    }
    out
}

struct SpillState {
    slot: HashMap<u64, usize>,
    ids: HashSet<u64>,
    spill_of: HashMap<u64, (Vec<Var>, Vec<Var>)>,
    tv: Var,
}

impl SpillState {
    fn ref_node(&self, v: &Var) -> Node {
        let slot = self.slot[&var_id(v)] as i128;
        Index(
            Name("locals", Some(self.tv.clone())),
            Number(Num::Int(Int128::from_i128(slot))),
        )
    }

    fn rw_expr(&self, e: &Node) -> Option<Node> {
        if let Kind::Name { var: Some(v), .. } = &*e.k() {
            if self.slot.contains_key(&var_id(v)) {
                return Some(self.ref_node(v));
            }
        }
        None
    }
}

fn spill(body: &mut Vec<Node>, base: usize) {
    let captured = captured(body);
    let mut cands: Vec<(Node, Vec<Var>)> = Vec::new();
    for (st, in_loop) in own_stats(body) {
        if !hoistable(&st) {
            continue;
        }
        let vs = decls(&st);
        if vs.is_empty() || (in_loop && vs.iter().any(|v| captured.contains(&var_id(v)))) {
            continue;
        }
        cands.push((st, vs));
    }
    if cands.is_empty() {
        return;
    }
    let need = need0(body) + base - LIMIT + 1;
    let mut chosen: Vec<Node> = Vec::new();
    let mut spill_of: HashMap<u64, (Vec<Var>, Vec<Var>)> = HashMap::new();
    let mut n = 0usize;
    for (st, vs) in cands {
        if n >= need {
            break;
        }
        let mut take = vs.len().min(need - n);
        let mut keep = vs.len() - take;
        if keep > LIMIT - 5 {
            take = vs.len() - (LIMIT - 5);
            keep = LIMIT - 5;
        }
        let nil_only = match &*st.k() {
            Kind::LocalFunction(_) => false,
            Kind::Local(l) => {
                l.exprs.is_empty()
                    || (l.exprs.len() == vs.len()
                        && l.exprs.iter().all(|e| matches!(&*e.k(), Kind::Nil)))
            }
            _ => false,
        };
        if keep > 0 && keep <= LIMIT - 5 && nil_only {
            let spill_vs = vs[vs.len() - take..].to_vec();
            let keep_vs = vs[..keep].to_vec();
            spill_of.insert(st.id, (spill_vs, keep_vs));
            chosen.push(st);
            n += take;
        } else {
            spill_of.insert(st.id, (vs.clone(), Vec::new()));
            chosen.push(st);
            n += vs.len();
        }
    }
    let tv = mkvar("locals", "local");
    let mut slot: HashMap<u64, usize> = HashMap::new();
    for st in &chosen {
        for v in &spill_of[&st.id].0 {
            let next = slot.len() + 1;
            slot.insert(var_id(v), next);
        }
    }
    let ids: HashSet<u64> = chosen.iter().map(|st| st.id).collect();
    let sp = SpillState {
        slot,
        ids,
        spill_of,
        tv: tv.clone(),
    };

    fn convert(stats: Vec<Node>, sp: &SpillState) -> Vec<Node> {
        let mut out: Vec<Node> = Vec::new();
        for st in stats {
            if sp.ids.contains(&st.id) {
                let (spill_vs, keep_vs) = sp.spill_of[&st.id].clone();
                if let Kind::LocalFunction(lf) = &*st.k() {
                    let func = lf.func.clone();
                    let func_body = match &*func.k() {
                        Kind::Function(f) => f.body.clone(),
                        _ => Vec::new(),
                    };
                    rewrite_lua_block(&func_body, &mut |e| sp.rw_expr(e));
                    for v in &spill_vs {
                        out.push(Assign(
                            vec![sp.ref_node(v)],
                            vec![ClosureExpr(None, Some(Vec::new()), Some(func.clone()))],
                        ));
                    }
                    continue;
                }
                let (exprs, vars_len) = match &*st.k() {
                    Kind::Local(l) => (l.exprs.clone(), l.vars.as_ref().map_or(0, |v| v.len())),
                    _ => (Vec::new(), 0),
                };
                if !keep_vs.is_empty() {
                    let names = keep_vs.iter().map(|v| var_name(v)).collect();
                    let kept: Vec<Node> = exprs.iter().take(keep_vs.len()).cloned().collect();
                    out.push(local_with_vars(names, kept, None, keep_vs.clone()));
                }
                let spill_t: Vec<Node> = spill_vs.iter().map(|v| sp.ref_node(v)).collect();
                let spill_e: Vec<Node> = if !exprs.is_empty() && exprs.len() == vars_len {
                    let start = keep_vs.len();
                    let end = (start + spill_t.len()).min(exprs.len());
                    exprs[start..end].to_vec()
                } else {
                    spill_t.iter().map(|_| Nil()).collect()
                };
                if spill_t.is_empty() {
                    continue;
                }
                if spill_t.len() <= REGISTERS {
                    out.push(Assign(spill_t, spill_e));
                } else {
                    let mut start = 0usize;
                    while start < spill_t.len() {
                        let end = (start + REGISTERS).min(spill_t.len());
                        out.push(Assign(
                            spill_t[start..end].to_vec(),
                            spill_e[start..end].to_vec(),
                        ));
                        start = end;
                    }
                }
                continue;
            }
            for br in children_of(&st)
                .iter()
                .map(|(b, _)| b.clone())
                .collect::<Vec<_>>()
            {
                let new = convert(br.get(&[]), sp);
                let mut scratch: Vec<Node> = Vec::new();
                br.set(&mut scratch, new);
            }
            out.push(st);
        }
        out
    }

    let locals_decl = local_with_vars(
        vec!["locals".to_string()],
        vec![Table(Vec::new())],
        None,
        vec![tv],
    );
    let mut converted: Vec<Node> = vec![locals_decl];
    converted.extend(convert(std::mem::take(body), &sp));
    *body = converted;
    rewrite_lua_block(body, &mut |e| sp.rw_expr(e));
}

fn rewrite_lua_expr(e: &Node, f: &mut dyn FnMut(&Node) -> Option<Node>) -> Node {
    {
        let mut k = e.km();
        match &mut *k {
            Kind::BinOp { left, right, .. } => {
                *left = rewrite_lua_expr(left, f);
                *right = rewrite_lua_expr(right, f);
            }
            Kind::UnOp { operand, .. } => {
                *operand = rewrite_lua_expr(operand, f);
            }
            Kind::Index { obj, key } => {
                *obj = rewrite_lua_expr(obj, f);
                *key = rewrite_lua_expr(key, f);
            }
            Kind::Call { func, args } => {
                *func = rewrite_lua_expr(func, f);
                let new: Vec<Node> = args.iter().map(|a| rewrite_lua_expr(a, f)).collect();
                *args = Box::new(new);
            }
            Kind::Method(d) => {
                d.obj = rewrite_lua_expr(&d.obj, f);
                let new: Vec<Node> = d.args.iter().map(|a| rewrite_lua_expr(a, f)).collect();
                d.args = new;
            }
            Kind::Paren { expr } => {
                *expr = rewrite_lua_expr(expr, f);
            }
            Kind::Table(fields) => {
                let new: Vec<Field> = fields
                    .iter()
                    .map(|Field(kind, k, v)| {
                        Field(
                            *kind,
                            if *kind == FieldKind::Expr {
                                k.as_ref().map(|x| rewrite_lua_expr(x, f))
                            } else {
                                k.clone()
                            },
                            rewrite_lua_expr(v, f),
                        )
                    })
                    .collect();
                *fields = new;
            }
            Kind::Function(func) => {
                let body = std::mem::take(&mut func.body);
                rewrite_lua_block(&body, f);
                func.body = body;
            }
            Kind::ClosureExpr(c) => {
                if let Some(func) = c.func.clone() {
                    if let Kind::Function(fd) = &mut *func.km() {
                        let body = std::mem::take(&mut fd.body);
                        rewrite_lua_block(&body, f);
                        fd.body = body;
                    }
                }
            }
            Kind::IfExpr(d) => {
                let d = &mut **d;
                let c: Vec<Node> = d.conds.iter().map(|x| rewrite_lua_expr(x, f)).collect();
                let v: Vec<Node> = d.values.iter().map(|x| rewrite_lua_expr(x, f)).collect();
                let o = rewrite_lua_expr(&d.orelse, f);
                d.conds = c;
                d.values = v;
                d.orelse = o;
            }
            _ => {}
        }
    }
    match f(e) {
        Some(r) => r,
        None => e.clone(),
    }
}

fn rewrite_lua_block(stats: &[Node], f: &mut dyn FnMut(&Node) -> Option<Node>) {
    for s in stats {
        rewrite_lua_stat(s, f);
    }
}

fn rewrite_lua_stat(s: &Node, f: &mut dyn FnMut(&Node) -> Option<Node>) {
    let mut k = s.km();
    match &mut *k {
        Kind::Local(l) => {
            let new: Vec<Node> = l.exprs.iter().map(|x| rewrite_lua_expr(x, f)).collect();
            l.exprs = new;
        }
        Kind::Assign { targets, exprs } => {
            let e: Vec<Node> = exprs.iter().map(|x| rewrite_lua_expr(x, f)).collect();
            let t: Vec<Node> = targets.iter().map(|x| rewrite_lua_expr(x, f)).collect();
            *exprs = Rc::new(e);
            *targets = Rc::new(t);
        }
        Kind::CompoundAssign { target, expr, .. } => {
            *expr = rewrite_lua_expr(expr, f);
            *target = rewrite_lua_expr(target, f);
        }
        Kind::CallStat { call } => {
            *call = rewrite_lua_expr(call, f);
        }
        Kind::Do { body } => rewrite_lua_block(body, f),
        Kind::While { cond, body } => {
            *cond = rewrite_lua_expr(cond, f);
            rewrite_lua_block(body, f);
        }
        Kind::Repeat { body, cond } => {
            rewrite_lua_block(body, f);
            *cond = rewrite_lua_expr(cond, f);
        }
        Kind::If(st) => {
            let t: Vec<Node> = st.tests.iter().map(|x| rewrite_lua_expr(x, f)).collect();
            st.tests = t;
            for b in &st.blocks {
                rewrite_lua_block(b, f);
            }
            if let Some(o) = &st.orelse {
                rewrite_lua_block(o, f);
            }
        }
        Kind::NumFor(st) => {
            st.start = rewrite_lua_expr(&st.start, f);
            st.stop = rewrite_lua_expr(&st.stop, f);
            if let Some(step) = &st.step {
                st.step = Some(rewrite_lua_expr(step, f));
            }
            rewrite_lua_block(&st.body, f);
        }
        Kind::GenFor(st) => {
            let e: Vec<Node> = st.exprs.iter().map(|x| rewrite_lua_expr(x, f)).collect();
            st.exprs = e;
            rewrite_lua_block(&st.body, f);
        }
        Kind::FunctionStat { target, func, .. } => {
            *target = rewrite_lua_expr(target, f);
            if let Kind::Function(fd) = &mut *func.km() {
                let body = std::mem::take(&mut fd.body);
                rewrite_lua_block(&body, f);
                fd.body = body;
            }
        }
        Kind::LocalFunction(st) => {
            if let Kind::Function(fd) = &mut *st.func.km() {
                let body = std::mem::take(&mut fd.body);
                rewrite_lua_block(&body, f);
                fd.body = body;
            }
        }
        Kind::Return { exprs } => {
            let e: Vec<Node> = exprs.iter().map(|x| rewrite_lua_expr(x, f)).collect();
            *exprs = e;
        }
        _ => {}
    }
}

pub fn relieve(main_body: &mut Vec<Node>) {
    let mut funcs: Vec<(Option<Node>, usize)> = vec![(None, 0)];
    for n in walk_block(main_body) {
        if let Kind::Function(f) = &*n.k() {
            funcs.push((
                Some(n.clone()),
                f.params.len() + if f.is_vararg { 1 } else { 0 },
            ));
        }
    }
    for (owner, base) in funcs {
        let mut body = match &owner {
            None => main_body.clone(),
            Some(n) => match &*n.k() {
                Kind::Function(f) => f.body.clone(),
                _ => Vec::new(),
            },
        };
        body = split_wide_assigns(body);
        body = collapse_nil_runs(body);
        let mut ctx = RefsCtx::new(&body);
        relieve_lists(&mut body, base, &mut ctx);
        if need(&body, base) > LIMIT {
            spill(&mut body, base);
            body = collapse_nil_runs(body);
        }
        match &owner {
            None => *main_body = body,
            Some(n) => {
                if let Kind::Function(f) = &mut *n.km() {
                    f.body = body;
                }
            }
        }
    }
}

// LeakD | leakd.fr
