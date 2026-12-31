// LeakD - made by prostone

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::common::py::Num;
use crate::ir::var::Var;
use crate::syntax::ast::{Kind, Node};

pub struct BlockData {
    pub id: u64,
    pub stats: Vec<Node>,
    pub term: Option<Term>,
    pub preds: Vec<Block>,
    pub tag: Option<Rc<str>>,
}

pub type Block = Rc<RefCell<BlockData>>;

#[derive(Clone)]
pub enum Term {
    Jump(Block),
    Cond(Node, Block, Block),
    Ret(Vec<Node>),
    Exit,
    ForIn(Box<(Vec<Node>, Vec<Node>, Block, Block)>),
    ForNum(Box<(Node, Vec<Node>, Block, Block)>),
}

static BLOCK_IDS: AtomicU64 = AtomicU64::new(0);

impl BlockData {
    pub fn new(stats: Vec<Node>) -> Block {
        let id = BLOCK_IDS.fetch_add(1, Ordering::Relaxed) + 1;
        Rc::new(RefCell::new(BlockData {
            id,
            stats,
            term: None,
            preds: Vec::new(),
            tag: None,
        }))
    }

    pub fn succs(&self) -> Vec<Block> {
        match &self.term {
            None => vec![],
            Some(Term::Jump(b)) => vec![b.clone()],
            Some(Term::Cond(_, a, b)) => vec![a.clone(), b.clone()],
            Some(Term::ForIn(t)) => {
                let (_, _, a, b) = &**t;
                vec![a.clone(), b.clone()]
            }
            Some(Term::ForNum(t)) => {
                let (_, _, a, b) = &**t;
                vec![a.clone(), b.clone()]
            }
            _ => vec![],
        }
    }
}

pub fn block(stats: Vec<Node>) -> Block {
    BlockData::new(stats)
}

#[derive(Clone)]
pub struct CFG {
    pub entry: Block,
    pub func: Option<u64>,
}

impl CFG {
    pub fn new(entry: Block) -> CFG {
        CFG { entry, func: None }
    }

    pub fn blocks(&self) -> Vec<Block> {
        let mut seen = HashSet::new();
        let mut order = Vec::new();
        let mut stack = vec![self.entry.clone()];
        while let Some(b) = stack.pop() {
            let id = b.borrow().id;
            if !seen.insert(id) {
                continue;
            }
            order.push(b.clone());
            let succs = b.borrow().succs();
            for s in succs.into_iter().rev() {
                if !seen.contains(&s.borrow().id) {
                    stack.push(s);
                }
            }
        }
        order
    }

    pub fn compute_preds(&mut self) -> Vec<Block> {
        let bl = self.blocks();
        for b in &bl {
            b.borrow_mut().preds.clear();
        }
        for b in &bl {
            let succs = b.borrow().succs();
            for s in succs {
                s.borrow_mut().preds.push(b.clone());
            }
        }
        bl
    }

    pub fn merge_equivalent_blocks(&mut self) -> bool {
        let blocks = self.blocks();
        if blocks.len() < 2 {
            return false;
        }
        let mut signatures: HashMap<u64, Sig> = HashMap::new();
        for b in &blocks {
            let bd = b.borrow();
            let term = bd.term.as_ref();
            let data = match term {
                None => Sig::Tuple(vec![Sig::Str("none".into())]),
                Some(Term::Cond(e, _, _)) => Sig::Tuple(vec![Sig::Str("cond".into()), node_sig(e)]),
                Some(Term::Ret(exprs)) => Sig::Tuple(vec![
                    Sig::Str("ret".into()),
                    Sig::List(exprs.iter().map(node_sig).collect()),
                ]),
                Some(Term::Jump(_)) => Sig::Tuple(vec![Sig::Str("jump".into())]),
                Some(Term::Exit) => Sig::Tuple(vec![Sig::Str("exit".into())]),
                Some(Term::ForIn(t)) => {
                    let (a, c, _, _) = &**t;
                    Sig::Tuple(vec![
                        Sig::Str("forin".into()),
                        Sig::List(a.iter().map(node_sig).collect()),
                        Sig::List(c.iter().map(node_sig).collect()),
                    ])
                }
                Some(Term::ForNum(t)) => {
                    let (v, c, _, _) = &**t;
                    Sig::Tuple(vec![
                        Sig::Str("fornum".into()),
                        node_sig(v),
                        Sig::List(c.iter().map(node_sig).collect()),
                    ])
                }
            };
            signatures.insert(
                bd.id,
                Sig::Tuple(vec![
                    match &bd.tag {
                        None => Sig::Nil,
                        Some(t) => Sig::Str(t.to_string()),
                    },
                    Sig::List(bd.stats.iter().map(node_sig).collect()),
                    data,
                ]),
            );
        }
        let mut groups: HashMap<Sig, usize> = HashMap::new();
        let mut partition: HashMap<u64, usize> = HashMap::new();
        for b in &blocks {
            let id = b.borrow().id;
            let sig = signatures.get(&id).unwrap().clone();
            let n = groups.len();
            let g = *groups.entry(sig).or_insert(n);
            partition.insert(id, g);
        }
        let mut converged = false;
        for _ in 0..blocks.len().min(200) {
            let mut newgroups: HashMap<Sig, usize> = HashMap::new();
            let mut refined: HashMap<u64, usize> = HashMap::new();
            for b in &blocks {
                let bd = b.borrow();
                let mut sig = vec![Sig::Int(partition[&bd.id] as i128)];
                for s in bd.succs() {
                    sig.push(Sig::Int(partition[&s.borrow().id] as i128));
                }
                let sig = Sig::Tuple(sig);
                let n = newgroups.len();
                let g = *newgroups.entry(sig).or_insert(n);
                refined.insert(bd.id, g);
            }
            let distinct: HashSet<usize> = partition.values().copied().collect();
            if newgroups.len() == distinct.len() {
                partition = refined;
                converged = true;
                break;
            }
            partition = refined;
        }
        if !converged {
            return false;
        }
        let mut representatives: HashMap<usize, Block> = HashMap::new();
        for b in &blocks {
            let id = b.borrow().id;
            representatives
                .entry(partition[&id])
                .or_insert_with(|| b.clone());
        }
        let mapping: HashMap<u64, Block> = blocks
            .iter()
            .map(|b| {
                let id = b.borrow().id;
                (id, representatives[&partition[&id]].clone())
            })
            .collect();
        if blocks.iter().all(|b| {
            let id = b.borrow().id;
            Rc::ptr_eq(&mapping[&id], b)
        }) {
            return false;
        }
        for b in &blocks {
            let term = b.borrow().term.clone();
            let newterm = match &term {
                Some(Term::Jump(t)) => {
                    let tid = t.borrow().id;
                    Some(Term::Jump(mapping[&tid].clone()))
                }
                Some(Term::Cond(e, x, y)) => {
                    let xid = x.borrow().id;
                    let yid = y.borrow().id;
                    Some(Term::Cond(
                        e.clone(),
                        mapping[&xid].clone(),
                        mapping[&yid].clone(),
                    ))
                }
                Some(Term::ForIn(t)) => {
                    let (a, c, x, y) = &**t;
                    let xid = x.borrow().id;
                    let yid = y.borrow().id;
                    Some(Term::ForIn(Box::new((
                        a.clone(),
                        c.clone(),
                        mapping[&xid].clone(),
                        mapping[&yid].clone(),
                    ))))
                }
                Some(Term::ForNum(t)) => {
                    let (v, c, x, y) = &**t;
                    let xid = x.borrow().id;
                    let yid = y.borrow().id;
                    Some(Term::ForNum(Box::new((
                        v.clone(),
                        c.clone(),
                        mapping[&xid].clone(),
                        mapping[&yid].clone(),
                    ))))
                }
                other => other.clone(),
            };
            b.borrow_mut().term = newterm;
        }
        let eid = self.entry.borrow().id;
        self.entry = mapping[&eid].clone();
        self.compute_preds();
        true
    }

    pub fn simplify(&mut self) -> bool {
        let mut changed = false;
        let bl = self.blocks();
        let mut target: HashMap<u64, Block> = HashMap::new();

        fn thread(b0: &Block, target: &mut HashMap<u64, Block>) -> Block {
            let mut b = b0.clone();
            let mut path: Vec<Block> = Vec::new();
            let mut seen: HashSet<u64> = HashSet::new();
            loop {
                let bd = b.borrow();
                let id = bd.id;
                let ok = bd.stats.is_empty()
                    && match &bd.term {
                        Some(Term::Jump(next)) => {
                            !Rc::ptr_eq(next, &b) && !seen.contains(&id) && {
                                let nd = next.borrow();
                                match &nd.term {
                                    Some(Term::ForIn(..)) | Some(Term::ForNum(..)) | None => false,
                                    _ => true,
                                }
                            }
                        }
                        _ => false,
                    };
                if !ok {
                    break;
                }
                let next = match &bd.term {
                    Some(Term::Jump(n)) => n.clone(),
                    _ => unreachable!(),
                };
                drop(bd);
                if let Some(t) = target.get(&id) {
                    b = t.clone();
                    break;
                }
                seen.insert(id);
                path.push(b.clone());
                b = next;
            }
            for p in &path {
                target.insert(p.borrow().id, b.clone());
            }
            b
        }

        for b in &bl {
            let term = b.borrow().term.clone();
            let newterm = match &term {
                Some(Term::Jump(t)) => {
                    let x = thread(t, &mut target);
                    if !Rc::ptr_eq(&x, t) {
                        changed = true;
                        Some(Term::Jump(x))
                    } else {
                        None
                    }
                }
                Some(Term::Cond(e, x, y)) => {
                    let nx = thread(x, &mut target);
                    let ny = thread(y, &mut target);
                    if !Rc::ptr_eq(&nx, x) || !Rc::ptr_eq(&ny, y) {
                        changed = true;
                        Some(Term::Cond(e.clone(), nx, ny))
                    } else {
                        None
                    }
                }
                Some(Term::ForIn(t)) => {
                    let (a, c, x, y) = &**t;
                    let nx = thread(x, &mut target);
                    let ny = thread(y, &mut target);
                    if !Rc::ptr_eq(&nx, x) || !Rc::ptr_eq(&ny, y) {
                        changed = true;
                        Some(Term::ForIn(Box::new((a.clone(), c.clone(), nx, ny))))
                    } else {
                        None
                    }
                }
                Some(Term::ForNum(t)) => {
                    let (v, c, x, y) = &**t;
                    let nx = thread(x, &mut target);
                    let ny = thread(y, &mut target);
                    if !Rc::ptr_eq(&nx, x) || !Rc::ptr_eq(&ny, y) {
                        changed = true;
                        Some(Term::ForNum(Box::new((v.clone(), c.clone(), nx, ny))))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(t) = newterm {
                b.borrow_mut().term = Some(t);
            }
        }
        drop(bl);
        let e = thread(&self.entry.clone(), &mut target);
        if !Rc::ptr_eq(&e, &self.entry) {
            self.entry = e;
            changed = true;
        }
        let bl = self.compute_preds();
        for b in &bl {
            loop {
                let t = match &b.borrow().term {
                    Some(Term::Jump(s)) => s.clone(),
                    _ => break,
                };
                let s_is_entry = Rc::ptr_eq(&t, &self.entry);
                let preds_ok = t.borrow().preds.len() == 1;
                if Rc::ptr_eq(&t, b) || !preds_ok || s_is_entry {
                    break;
                }
                changed = true;
                {
                    let s_stats = t.borrow().stats.clone();
                    let s_term = t.borrow().term.clone();
                    b.borrow_mut().stats.extend(s_stats);
                    b.borrow_mut().term = s_term;
                }
                let succs = t.borrow().succs();
                for x in succs {
                    let mut xd = x.borrow_mut();
                    for p in xd.preds.iter_mut() {
                        if Rc::ptr_eq(p, &t) {
                            *p = b.clone();
                        }
                    }
                }
                {
                    let mut td = t.borrow_mut();
                    td.preds.clear();
                    td.term = Some(Term::Exit);
                    td.stats.clear();
                }
            }
        }
        self.compute_preds();
        if !self.entry.borrow().preds.is_empty() {
            let pre = BlockData::new(Vec::new());
            pre.borrow_mut().term = Some(Term::Jump(self.entry.clone()));
            self.entry = pre;
            self.compute_preds();
            changed = true;
        }
        changed
    }
}

// leakd.fr

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum Sig {
    Nil,
    Int(i128),
    Float(u64),
    Str(String),
    Bool(bool),
    List(Vec<Sig>),
    Tuple(Vec<Sig>),
    Var(u64),
    Obj(u64),
}

fn num_sig(n: &Num) -> Sig {
    match n {
        Num::Int(i) => Sig::Int((*i).to_i128()),
        Num::Float(f) => Sig::Float(f.to_bits()),
    }
}

fn vars_sig(v: &Option<Vec<Var>>) -> Sig {
    match v {
        None => Sig::Nil,
        Some(list) => Sig::List(
            list.iter()
                .map(|x| Sig::Var(crate::ir::var::var_id(x)))
                .collect(),
        ),
    }
}

fn opt_node_sig(v: &Option<Node>) -> Sig {
    match v {
        None => Sig::Nil,
        Some(n) => node_sig(n),
    }
}

fn opt_str_sig(v: &Option<String>) -> Sig {
    match v {
        None => Sig::Nil,
        Some(s) => Sig::Str(s.clone()),
    }
}

pub fn node_sig(n: &Node) -> Sig {
    let k = n.k();
    let t = kind_tag(&k);
    let fields: Vec<Sig> = match &*k {
        Kind::Nil | Kind::TrueE | Kind::FalseE | Kind::Vararg | Kind::Break | Kind::Continue => {
            vec![]
        }
        Kind::Number(v) => vec![num_sig(&v.to_num())],
        Kind::Str(s) => vec![Sig::Str(s.to_string())],
        Kind::Name { name, var } => vec![
            Sig::Str(name.to_string()),
            match var {
                None => Sig::Nil,
                Some(v) => Sig::Var(crate::ir::var::var_id(v)),
            },
        ],
        Kind::Function(f) => vec![
            Sig::List(f.params.iter().map(|p| Sig::Str(p.clone())).collect()),
            Sig::Bool(f.is_vararg),
            Sig::List(f.body.iter().map(node_sig).collect()),
            opt_str_sig(&f.name),
            vars_sig(&f.pvars),
        ],
        Kind::Table(fields) => vec![Sig::List(
            fields
                .iter()
                .map(|crate::syntax::ast::Field(kind, key, value)| {
                    Sig::Tuple(vec![
                        Sig::Str(
                            match kind {
                                crate::syntax::ast::FieldKind::Pos => "pos",
                                crate::syntax::ast::FieldKind::Named => "named",
                                crate::syntax::ast::FieldKind::Expr => "expr",
                            }
                            .to_string(),
                        ),
                        opt_node_sig(key),
                        node_sig(value),
                    ])
                })
                .collect(),
        )],
        Kind::BinOp { op, left, right } => {
            vec![Sig::Str((*op).to_string()), node_sig(left), node_sig(right)]
        }
        Kind::UnOp { op, operand } => vec![Sig::Str((*op).to_string()), node_sig(operand)],
        Kind::Index { obj, key } => vec![node_sig(obj), node_sig(key)],
        Kind::Call { func, args } => {
            vec![
                node_sig(func),
                Sig::List(args.iter().map(node_sig).collect()),
            ]
        }
        Kind::Method(d) => vec![
            node_sig(&d.obj),
            Sig::Str(d.name.clone()),
            Sig::List(d.args.iter().map(node_sig).collect()),
        ],
        Kind::Paren { expr } => vec![node_sig(expr)],
        Kind::IfExpr(d) => vec![
            Sig::List(d.conds.iter().map(node_sig).collect()),
            Sig::List(d.values.iter().map(node_sig).collect()),
            node_sig(&d.orelse),
        ],
        Kind::Local(l) => vec![
            Sig::List(l.names.iter().map(|s| Sig::Str(s.clone())).collect()),
            Sig::List(l.exprs.iter().map(node_sig).collect()),
            match &l.attribs {
                None => Sig::Nil,
                Some(a) => Sig::List(
                    a.iter()
                        .map(|x| match x {
                            None => Sig::Nil,
                            Some(s) => Sig::Str(s.clone()),
                        })
                        .collect(),
                ),
            },
            vars_sig(&l.vars),
        ],
        Kind::Assign { targets, exprs } => vec![
            Sig::List(targets.iter().map(node_sig).collect()),
            Sig::List(exprs.iter().map(node_sig).collect()),
        ],
        Kind::CompoundAssign { op, target, expr } => {
            vec![
                Sig::Str((*op).to_string()),
                node_sig(target),
                node_sig(expr),
            ]
        }
        Kind::CallStat { call } => vec![node_sig(call)],
        Kind::Do { body } => vec![Sig::List(body.iter().map(node_sig).collect())],
        Kind::While { cond, body } => {
            vec![
                node_sig(cond),
                Sig::List(body.iter().map(node_sig).collect()),
            ]
        }
        Kind::Repeat { body, cond } => {
            vec![
                Sig::List(body.iter().map(node_sig).collect()),
                node_sig(cond),
            ]
        }
        Kind::If(s) => vec![
            Sig::List(s.tests.iter().map(node_sig).collect()),
            Sig::List(
                s.blocks
                    .iter()
                    .map(|b| Sig::List(b.iter().map(node_sig).collect()))
                    .collect(),
            ),
            match &s.orelse {
                None => Sig::Nil,
                Some(b) => Sig::List(b.iter().map(node_sig).collect()),
            },
        ],
        Kind::NumFor(s) => vec![
            Sig::Str(s.var.clone()),
            node_sig(&s.start),
            node_sig(&s.stop),
            opt_node_sig(&s.step),
            Sig::List(s.body.iter().map(node_sig).collect()),
            vars_sig(&s.vars),
        ],
        Kind::GenFor(s) => vec![
            Sig::List(s.names.iter().map(|x| Sig::Str(x.clone())).collect()),
            Sig::List(s.exprs.iter().map(node_sig).collect()),
            Sig::List(s.body.iter().map(node_sig).collect()),
            vars_sig(&s.vars),
        ],
        Kind::FunctionStat {
            target,
            func,
            is_method,
        } => {
            vec![node_sig(target), node_sig(func), Sig::Bool(*is_method)]
        }
        Kind::LocalFunction(s) => vec![
            Sig::Str(s.name.clone()),
            node_sig(&s.func),
            vars_sig(&s.vars),
        ],
        Kind::Return { exprs } => vec![Sig::List(exprs.iter().map(node_sig).collect())],
        Kind::Goto { label } => vec![Sig::Str(label.clone())],
        Kind::Label { label } => vec![Sig::Str(label.clone())],
        Kind::Comment { text } => vec![Sig::Str(text.clone())],
        Kind::MultiRef { var } => vec![Sig::Var(crate::ir::var::var_id(var))],
        Kind::SelectN { var, index } => {
            vec![
                Sig::Var(crate::ir::var::var_id(var)),
                Sig::Int(*index as i128),
            ]
        }
        Kind::ClosureExpr(c) => vec![
            match &c.proto {
                None => Sig::Nil,
                Some(k) => key_sig(k),
            },
            vars_sig(&c.upvals),
            opt_node_sig(&c.func),
        ],
        Kind::MultiAssign { var, expr } => {
            vec![Sig::Var(crate::ir::var::var_id(var)), node_sig(expr)]
        }
        Kind::SetListMulti { table, index, expr } => {
            vec![node_sig(table), node_sig(index), node_sig(expr)]
        }
        Kind::Close { var } => vec![node_sig(var)],
    };
    Sig::Tuple(
        std::iter::once(Sig::Str(t.to_string()))
            .chain(fields)
            .collect(),
    )
}

fn key_sig(k: &crate::syntax::ast::Key) -> Sig {
    match k {
        crate::syntax::ast::Key::Id(i) => Sig::Int(*i as i128),
        crate::syntax::ast::Key::Str(s) => Sig::Str(s.clone()),
        crate::syntax::ast::Key::Num(n) => Sig::Int(*n as i128),
        crate::syntax::ast::Key::Tuple(v) => Sig::Tuple(v.iter().map(key_sig).collect()),
    }
}

fn kind_tag(k: &Kind) -> &'static str {
    crate::syntax::ast::kind_name(k)
}

// leakd.fr - by prostone
