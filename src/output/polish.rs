// LeakD deobfuscator - leakd.fr

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::var::{mkvar, var_name, Var, VarInfo};
use crate::syntax::ast::{
    fresh_copy, is_ident, rewrite_block, rewrite_stat, walk, walk_block, Assign, BinOp, Break,
    CallStat, Field, FieldKind, GenFor, If, Kind, Local, Node, NumFor, Number, UnOp,
};

fn vid(v: &Var) -> usize {
    Rc::as_ptr(v) as usize
}

fn vars_nonempty(v: &Option<Vec<Var>>) -> bool {
    v.as_ref().map(|x| !x.is_empty()).unwrap_or(false)
}

fn no_attribs(a: &Option<Vec<Option<String>>>) -> bool {
    match a {
        None => true,
        Some(v) => v.is_empty(),
    }
}

fn any_attr(a: &Option<Vec<Option<String>>>) -> bool {
    match a {
        None => false,
        Some(v) => v
            .iter()
            .any(|x| x.as_ref().map(|s| !s.is_empty()).unwrap_or(false)),
    }
}

fn is_literal(n: &Node) -> bool {
    matches!(
        &*n.k(),
        Kind::Number(_) | Kind::Str(_) | Kind::Nil | Kind::TrueE | Kind::FalseE
    )
}

fn is_name(e: &Node, v: &Var) -> bool {
    match &*e.k() {
        Kind::Name { var: Some(x), .. } => Rc::ptr_eq(x, v),
        _ => false,
    }
}

fn is_nil(n: &Node) -> bool {
    matches!(&*n.k(), Kind::Nil)
}

fn num_eq(a: &Num, b: &Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x == y,
        _ => a.as_f64() == b.as_f64(),
    }
}

fn num_le(a: &Num, b: &Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x <= y,
        _ => a.as_f64() <= b.as_f64(),
    }
}

fn num_is_nan(a: &Num) -> bool {
    matches!(a, Num::Float(f) if f.is_nan())
}

fn strip_paren(e: &Node) -> Node {
    let mut cur = e.clone();
    loop {
        let next = match &*cur.k() {
            Kind::Paren { expr } => Some(expr.clone()),
            _ => None,
        };
        match next {
            Some(n) => cur = n,
            None => return cur,
        }
    }
}

fn as_binop(n: &Node) -> Option<(String, Node, Node)> {
    match &*n.k() {
        Kind::BinOp { op, left, right } => Some(((*op).to_string(), left.clone(), right.clone())),
        _ => None,
    }
}

fn as_unop(n: &Node) -> Option<(String, Node)> {
    match &*n.k() {
        Kind::UnOp { op, operand } => Some(((*op).to_string(), operand.clone())),
        _ => None,
    }
}

fn as_call(n: &Node) -> Option<(Node, Vec<Node>)> {
    match &*n.k() {
        Kind::Call { func, args } => Some((func.clone(), args.as_ref().clone())),
        _ => None,
    }
}

fn as_index(n: &Node) -> Option<(Node, Node)> {
    match &*n.k() {
        Kind::Index { obj, key } => Some((obj.clone(), key.clone())),
        _ => None,
    }
}

fn as_str(n: &Node) -> Option<String> {
    match &*n.k() {
        Kind::Str(s) => Some(s.to_string()),
        _ => None,
    }
}

fn as_number(n: &Node) -> Option<Num> {
    match &*n.k() {
        Kind::Number(v) => Some(v.to_num()),
        _ => None,
    }
}

fn assign_parts(n: &Node) -> Option<(Vec<Node>, Vec<Node>)> {
    match &*n.k() {
        Kind::Assign { targets, exprs } => Some(((**targets).clone(), (**exprs).clone())),
        _ => None,
    }
}

struct LocalData {
    names: Vec<String>,
    exprs: Vec<Node>,
    attribs: Option<Vec<Option<String>>>,
    vars: Option<Vec<Var>>,
}

fn local_data(n: &Node) -> Option<LocalData> {
    match &*n.k() {
        Kind::Local(l) => Some(LocalData {
            names: l.names.clone(),
            exprs: l.exprs.clone(),
            attribs: l.attribs.clone(),
            vars: l.vars.clone(),
        }),
        _ => None,
    }
}

fn local_single_var(ld: &LocalData, v: &Var) -> bool {
    match &ld.vars {
        Some(vs) => vs.len() == 1 && Rc::ptr_eq(&vs[0], v),
        None => false,
    }
}

fn table_fields(n: &Node) -> Option<Vec<Field>> {
    match &*n.k() {
        Kind::Table(fields) => Some(
            fields
                .iter()
                .map(|Field(k, key, v)| Field(*k, key.clone(), v.clone()))
                .collect(),
        ),
        _ => None,
    }
}

fn expr_key_literal(k: &Option<Node>) -> bool {
    match k {
        Some(n) => is_literal(n),
        None => false,
    }
}

fn set_genfor_vars(n: &Node, vars: Vec<Var>) {
    if let Kind::GenFor(g) = &mut *n.km() {
        g.vars = Some(vars);
    }
}

fn set_numfor_vars(n: &Node, vars: Vec<Var>) {
    if let Kind::NumFor(st) = &mut *n.km() {
        st.vars = Some(vars);
    }
}

fn set_local_vars(n: &Node, vars: Vec<Var>) {
    if let Kind::Local(l) = &mut *n.km() {
        l.vars = Some(vars);
    }
}

#[derive(Clone)]
pub(crate) enum ListRef {
    Root,
    Function(Node),
    Do(Node),
    While(Node),
    Repeat(Node),
    NumFor(Node),
    GenFor(Node),
    IfBlock(Node, usize),
    IfElse(Node),
}

fn list_key(l: &ListRef) -> (u64, usize) {
    match l {
        ListRef::Root => (0, 0),
        ListRef::Function(n) => (n.id, 0),
        ListRef::Do(n) => (n.id, 0),
        ListRef::While(n) => (n.id, 0),
        ListRef::Repeat(n) => (n.id, 0),
        ListRef::NumFor(n) => (n.id, 0),
        ListRef::GenFor(n) => (n.id, 0),
        ListRef::IfBlock(n, i) => (n.id, i + 1),
        ListRef::IfElse(n) => (n.id, usize::MAX),
    }
}

fn blocks_of(s: &Node) -> Vec<ListRef> {
    match &*s.k() {
        Kind::If(st) => {
            let mut out: Vec<ListRef> = (0..st.blocks.len())
                .map(|i| ListRef::IfBlock(s.clone(), i))
                .collect();
            if st.orelse.as_ref().map(|o| !o.is_empty()).unwrap_or(false) {
                out.push(ListRef::IfElse(s.clone()));
            }
            out
        }
        Kind::While { .. } => vec![ListRef::While(s.clone())],
        Kind::Repeat { .. } => vec![ListRef::Repeat(s.clone())],
        Kind::NumFor(_) => vec![ListRef::NumFor(s.clone())],
        Kind::GenFor(_) => vec![ListRef::GenFor(s.clone())],
        Kind::Do { .. } => vec![ListRef::Do(s.clone())],
        _ => Vec::new(),
    }
}

fn read_list(root: &[Node], l: &ListRef) -> Vec<Node> {
    match l {
        ListRef::Root => root.to_vec(),
        ListRef::Function(n) => match &*n.k() {
            Kind::Function(f) => f.body.clone(),
            _ => Vec::new(),
        },
        ListRef::Do(n) => match &*n.k() {
            Kind::Do { body } => body.clone(),
            _ => Vec::new(),
        },
        ListRef::While(n) => match &*n.k() {
            Kind::While { body, .. } => body.as_ref().clone(),
            _ => Vec::new(),
        },
        ListRef::Repeat(n) => match &*n.k() {
            Kind::Repeat { body, .. } => body.as_ref().clone(),
            _ => Vec::new(),
        },
        ListRef::NumFor(n) => match &*n.k() {
            Kind::NumFor(s) => s.body.clone(),
            _ => Vec::new(),
        },
        ListRef::GenFor(n) => match &*n.k() {
            Kind::GenFor(s) => s.body.clone(),
            _ => Vec::new(),
        },
        ListRef::IfBlock(n, i) => match &*n.k() {
            Kind::If(s) => s.blocks.get(*i).cloned().unwrap_or_default(),
            _ => Vec::new(),
        },
        ListRef::IfElse(n) => match &*n.k() {
            Kind::If(s) => s.orelse.clone().unwrap_or_default(),
            _ => Vec::new(),
        },
    }
}

fn list_len(root: &[Node], l: &ListRef) -> usize {
    match l {
        ListRef::Root => root.len(),
        ListRef::Function(n) => match &*n.k() {
            Kind::Function(f) => f.body.len(),
            _ => 0,
        },
        ListRef::Do(n) => match &*n.k() {
            Kind::Do { body } => body.len(),
            _ => 0,
        },
        ListRef::While(n) => match &*n.k() {
            Kind::While { body, .. } => body.len(),
            _ => 0,
        },
        ListRef::Repeat(n) => match &*n.k() {
            Kind::Repeat { body, .. } => body.len(),
            _ => 0,
        },
        ListRef::NumFor(n) => match &*n.k() {
            Kind::NumFor(s) => s.body.len(),
            _ => 0,
        },
        ListRef::GenFor(n) => match &*n.k() {
            Kind::GenFor(s) => s.body.len(),
            _ => 0,
        },
        ListRef::IfBlock(n, i) => match &*n.k() {
            Kind::If(s) => s.blocks.get(*i).map(|b| b.len()).unwrap_or(0),
            _ => 0,
        },
        ListRef::IfElse(n) => match &*n.k() {
            Kind::If(s) => s.orelse.as_ref().map(|o| o.len()).unwrap_or(0),
            _ => 0,
        },
    }
}

fn with_list<R>(
    root: &mut Vec<Node>,
    l: &ListRef,
    f: &mut dyn FnMut(&mut Vec<Node>) -> R,
) -> Option<R> {
    match l {
        ListRef::Root => Some(f(root)),
        ListRef::Function(n) => {
            let mut k = n.km();
            if let Kind::Function(fd) = &mut *k {
                Some(f(&mut fd.body))
            } else {
                None
            }
        }
        ListRef::Do(n) => {
            let mut k = n.km();
            if let Kind::Do { body } = &mut *k {
                Some(f(body))
            } else {
                None
            }
        }
        ListRef::While(n) => {
            let mut k = n.km();
            if let Kind::While { body, .. } = &mut *k {
                Some(f(body))
            } else {
                None
            }
        }
        ListRef::Repeat(n) => {
            let mut k = n.km();
            if let Kind::Repeat { body, .. } = &mut *k {
                Some(f(body))
            } else {
                None
            }
        }
        ListRef::NumFor(n) => {
            let mut k = n.km();
            if let Kind::NumFor(st) = &mut *k {
                Some(f(&mut st.body))
            } else {
                None
            }
        }
        ListRef::GenFor(n) => {
            let mut k = n.km();
            if let Kind::GenFor(st) = &mut *k {
                Some(f(&mut st.body))
            } else {
                None
            }
        }
        ListRef::IfBlock(n, idx) => {
            let mut k = n.km();
            if let Kind::If(st) = &mut *k {
                match st.blocks.get_mut(*idx) {
                    Some(b) => Some(f(b)),
                    None => None,
                }
            } else {
                None
            }
        }
        ListRef::IfElse(n) => {
            let mut k = n.km();
            if let Kind::If(st) = &mut *k {
                match st.orelse.as_mut() {
                    Some(o) => Some(f(o)),
                    None => None,
                }
            } else {
                None
            }
        }
    }
}

// LeakD | leakd.fr

fn all_list_refs(body: &[Node]) -> Vec<ListRef> {
    let mut out: Vec<ListRef> = vec![ListRef::Root];
    let mut stack: Vec<ListRef> = vec![ListRef::Root];
    let mut seen: HashSet<(u64, usize)> = HashSet::new();
    seen.insert(list_key(&ListRef::Root));
    while let Some(lr) = stack.pop() {
        let stats = read_list(body, &lr);
        let mut node_stack: Vec<Node> = stats.clone();
        while let Some(n) = node_stack.pop() {
            if matches!(&*n.k(), Kind::Function(_)) {
                let key = (n.id, 0);
                if seen.insert(key) {
                    let l = ListRef::Function(n.clone());
                    out.push(l.clone());
                    stack.push(l);
                }
                continue;
            }
            node_stack.extend(n.k().children());
        }
        for s in &stats {
            for b in blocks_of(s) {
                let key = list_key(&b);
                if seen.insert(key) {
                    out.push(b.clone());
                    stack.push(b);
                }
            }
        }
    }
    out
}

fn replace_range(lst: &mut Vec<Node>, start: usize, end: usize, items: Vec<Node>) {
    let _ = lst.splice(start..end, items).count();
}

fn insert_items(lst: &mut Vec<Node>, idx: usize, items: Vec<Node>) {
    let _ = lst.splice(idx..idx, items).count();
}

pub const ENV_NAMES: [&str; 2] = ["_G", "_ENV"];
pub const DYNAMIC_LITERAL: &str = "<dynamic>";
pub const ENV_CALLS: [&str; 3] = ["getfenv", "getgenv", "getrenv"];

fn is_env_obj(e: &Node, aliases: &HashSet<usize>) -> bool {
    match &*e.k() {
        Kind::Paren { expr } => is_env_obj(expr, aliases),
        Kind::Name { name, var } => match var {
            None => ENV_NAMES.contains(&&**name),
            Some(v) => aliases.contains(&vid(v)),
        },
        Kind::Call { func, .. } => match &*func.k() {
            Kind::Name { name, var: None } => ENV_CALLS.contains(&&**name),
            _ => false,
        },
        Kind::BinOp { op, left, right } if *op == "and" || *op == "or" => {
            is_env_obj(left, aliases) || is_env_obj(right, aliases)
        }
        _ => false,
    }
}

pub struct Info {
    pub assigns: HashMap<usize, i64>,
    pub uses: HashMap<usize, Vec<Node>>,
    pub global_assigned: HashSet<String>,
    pub env_tamper: bool,
    pub refs: HashMap<usize, i64>,
    pub env_keys: HashSet<String>,
    pub env_aliases: HashSet<usize>,
    pub inits: HashMap<usize, Node>,
}

impl Info {
    pub fn new(body: &[Node]) -> Info {
        let nodes = walk_block(body);
        let mut assigns: HashMap<usize, i64> = HashMap::new();
        let mut uses: HashMap<usize, Vec<Node>> = HashMap::new();
        let mut refs: HashMap<usize, i64> = HashMap::new();
        let mut global_assigned: HashSet<String> = HashSet::new();
        let mut inits: HashMap<usize, Node> = HashMap::new();
        let mut target_ids: HashSet<u64> = HashSet::new();
        let mut callees: HashSet<u64> = HashSet::new();
        let mut tamper = false;

        for n in &nodes {
            match &*n.k() {
                Kind::Assign { targets, .. } => {
                    for tg in targets.iter() {
                        if let Kind::Name { name, var } = &*tg.k() {
                            target_ids.insert(tg.id);
                            match var {
                                None => {
                                    global_assigned.insert(name.to_string());
                                }
                                Some(v) => {
                                    *assigns.entry(vid(v)).or_insert(0) += 1;
                                }
                            }
                        }
                    }
                }
                Kind::CompoundAssign { target, .. } => {
                    if let Kind::Name { name, var } = &*target.k() {
                        match var {
                            None => {
                                global_assigned.insert(name.to_string());
                            }
                            Some(v) => {
                                *assigns.entry(vid(v)).or_insert(0) += 1;
                            }
                        }
                    }
                }
                Kind::FunctionStat { target, .. } => {
                    if let Kind::Name { name, var } = &*target.k() {
                        target_ids.insert(target.id);
                        match var {
                            None => {
                                global_assigned.insert(name.to_string());
                            }
                            Some(v) => {
                                *assigns.entry(vid(v)).or_insert(0) += 1;
                            }
                        }
                    }
                }
                Kind::Local(l) => {
                    if vars_nonempty(&l.vars) && l.vars.as_ref().unwrap().len() == l.exprs.len() {
                        for (v, e) in l.vars.as_ref().unwrap().iter().zip(l.exprs.iter()) {
                            inits.insert(vid(v), e.clone());
                        }
                    }
                }
                Kind::Call { func, .. } => {
                    callees.insert(func.id);
                }
                _ => {}
            }
        }

        let empty_aliases: HashSet<usize> = HashSet::new();
        let mut aliases: HashSet<usize> = HashSet::new();
        for n in &nodes {
            match &*n.k() {
                Kind::Name { name, var } => match var {
                    Some(v) => {
                        *refs.entry(vid(v)).or_insert(0) += 1;
                        if !target_ids.contains(&n.id) {
                            uses.entry(vid(v)).or_insert_with(Vec::new).push(n.clone());
                        }
                    }
                    None => {
                        if &**name == "setfenv"
                            || (&**name == "getfenv" && !callees.contains(&n.id))
                        {
                            tamper = true;
                        }
                    }
                },
                Kind::Local(l) => {
                    if vars_nonempty(&l.vars) && l.vars.as_ref().unwrap().len() == l.exprs.len() {
                        for (v, e) in l.vars.as_ref().unwrap().iter().zip(l.exprs.iter()) {
                            if is_env_obj(e, &empty_aliases)
                                && assigns.get(&vid(v)).copied().unwrap_or(0) == 0
                            {
                                aliases.insert(vid(v));
                            }
                        }
                    }
                }
                _ => {}
            }
        }

        let mut info = Info {
            assigns,
            uses,
            global_assigned,
            env_tamper: tamper,
            refs,
            env_keys: HashSet::new(),
            env_aliases: aliases,
            inits,
        };
        if tamper {
            return info;
        }

        let aliases = info.env_aliases.clone();
        let mut envish: HashMap<u64, Node> = HashMap::new();
        for n in &nodes {
            if is_env_obj(n, &aliases) {
                envish.insert(n.id, n.clone());
            }
        }
        let mut inner: HashSet<u64> = HashSet::new();
        for n in envish.values() {
            if matches!(&*n.k(), Kind::BinOp { .. } | Kind::Paren { .. }) {
                for c in n.k().children() {
                    if envish.contains_key(&c.id) {
                        inner.insert(c.id);
                    }
                }
            }
        }
        let mut keys: HashSet<String> = HashSet::new();
        let mut used: HashSet<u64> = HashSet::new();
        for n in &nodes {
            if let Kind::Index { obj, .. } = &*n.k() {
                if envish.contains_key(&obj.id) {
                    used.insert(obj.id);
                }
            } else if let Kind::Call { func, args } = &*n.k() {
                if let Kind::Name { name, var: None } = &*func.k() {
                    if &**name == "rawget" && !args.is_empty() && envish.contains_key(&args[0].id) {
                        used.insert(args[0].id);
                    }
                }
            } else if let Kind::Local(l) = &*n.k() {
                if vars_nonempty(&l.vars) && l.vars.as_ref().unwrap().len() == l.exprs.len() {
                    for (v, e) in l.vars.as_ref().unwrap().iter().zip(l.exprs.iter()) {
                        if aliases.contains(&vid(v)) {
                            used.insert(e.id);
                        }
                    }
                }
            }
            let (targets, assign_exprs): (Vec<Node>, Option<Vec<Node>>) = match &*n.k() {
                Kind::Assign { targets, exprs } => ((**targets).clone(), Some((**exprs).clone())),
                Kind::CompoundAssign { target, .. } => (vec![target.clone()], None),
                Kind::FunctionStat { target, .. } => (vec![target.clone()], None),
                _ => continue,
            };
            for (k_i, tg) in targets.iter().enumerate() {
                if let Kind::Index { obj, key } = &*tg.k() {
                    if envish.contains_key(&obj.id) {
                        match &*key.k() {
                            Kind::Str(s) => {
                                keys.insert(s.to_string());
                            }
                            _ => {
                                let val_lit = match &assign_exprs {
                                    Some(es) if es.len() == targets.len() => is_literal(&es[k_i]),
                                    _ => false,
                                };
                                if val_lit {
                                    keys.insert(DYNAMIC_LITERAL.to_string());
                                    continue;
                                }
                                info.env_tamper = true;
                                return info;
                            }
                        }
                    }
                }
            }
        }
        for i in envish.keys() {
            if !inner.contains(i) && !used.contains(i) {
                info.env_tamper = true;
                return info;
            }
        }
        info.env_keys = keys;
        info
    }

    pub fn global_stable(&self, name: &str) -> bool {
        self.global_inert(name) && !self.env_keys.contains(DYNAMIC_LITERAL)
    }

    pub fn global_inert(&self, name: &str) -> bool {
        !self.global_assigned.contains(name) && !self.env_keys.contains(name) && !self.env_tamper
    }
}

fn is_pure_value(e: &Node) -> bool {
    match &*e.k() {
        Kind::Number(_)
        | Kind::Str(_)
        | Kind::Nil
        | Kind::TrueE
        | Kind::FalseE
        | Kind::Name { .. }
        | Kind::Vararg => true,
        Kind::Paren { expr } => is_pure_value(expr),
        _ => false,
    }
}

fn pure_body(f: &Node) -> bool {
    let (is_vararg, body) = match &*f.k() {
        Kind::Function(fd) => (fd.is_vararg, fd.body.clone()),
        _ => return false,
    };
    if is_vararg && body.is_empty() {
        return true;
    }
    for st in &body {
        if let Kind::Return { exprs } = &*st.k() {
            if exprs.iter().all(is_literal) {
                continue;
            }
        }
        return false;
    }
    true
}

fn no_fallthrough(blk: &[Node]) -> bool {
    let s = match blk.last() {
        None => return false,
        Some(s) => s,
    };
    match &*s.k() {
        Kind::Return { .. } | Kind::Break | Kind::Continue | Kind::Goto { .. } => true,
        Kind::CallStat { call } => {
            if let Kind::Call { func, .. } = &*call.k() {
                matches!(&*func.k(), Kind::Name { name, var: None } if &**name == "error")
            } else {
                false
            }
        }
        Kind::If(st) => {
            st.blocks.iter().all(|b| no_fallthrough(b))
                && st
                    .orelse
                    .as_ref()
                    .map(|o| no_fallthrough(o))
                    .unwrap_or(false)
        }
        Kind::Do { body } => no_fallthrough(body),
        _ => false,
    }
}

fn has_own_jump(stats: &[Node]) -> bool {
    let mut stack: Vec<Node> = stats.to_vec();
    while let Some(s) = stack.pop() {
        match &*s.k() {
            Kind::Break | Kind::Continue | Kind::Goto { .. } => return true,
            Kind::If(st) => {
                for b in &st.blocks {
                    stack.extend(b.iter().cloned());
                }
                if let Some(o) = &st.orelse {
                    stack.extend(o.iter().cloned());
                }
            }
            Kind::Do { body } => stack.extend(body.iter().cloned()),
            _ => {}
        }
    }
    false
}

fn has_own_continue(stats: &[Node]) -> bool {
    let mut stack: Vec<Node> = stats.to_vec();
    while let Some(s) = stack.pop() {
        match &*s.k() {
            Kind::Continue => return true,
            Kind::If(st) => {
                for b in &st.blocks {
                    stack.extend(b.iter().cloned());
                }
                if let Some(o) = &st.orelse {
                    stack.extend(o.iter().cloned());
                }
            }
            Kind::Do { body } => stack.extend(body.iter().cloned()),
            _ => {}
        }
    }
    false
}

fn reads_in(node: &Node, v: &Var) -> usize {
    walk(node).iter().filter(|n| is_name(n, v)).count()
}

pub fn inline_aliases(body: &mut Vec<Node>) -> bool {
    let mut changed = false;
    let mut info = Info::new(body);
    let lists = all_list_refs(body);
    for lr in lists {
        let mut i = 0usize;
        loop {
            if i >= list_len(body, &lr) {
                break;
            }
            let mut deleted = false;
            with_list(body, &lr, &mut |lst| {
                let s = lst[i].clone();
                let ld = match local_data(&s) {
                    Some(x) => x,
                    None => return,
                };
                let one_var = ld.vars.as_ref().map(|v| v.len() == 1).unwrap_or(false);
                if !one_var || ld.exprs.len() != 1 || !no_attribs(&ld.attribs) {
                    return;
                }
                let x = ld.vars.as_ref().unwrap()[0].clone();
                let e = ld.exprs[0].clone();
                if info.assigns.get(&vid(&x)).copied().unwrap_or(0) != 0 {
                    return;
                }
                let (ename, evar) = match &*e.k() {
                    Kind::Name { name, var } => (name.clone(), var.clone()),
                    _ => return,
                };
                let mut ok = false;
                match &evar {
                    None => {
                        if info.global_stable(&ename) && is_ident(&ename) {
                            ok = true;
                        }
                    }
                    Some(ev) => {
                        if info.assigns.get(&vid(ev)).copied().unwrap_or(0) == 0
                            && !Rc::ptr_eq(ev, &x)
                        {
                            ok = true;
                        }
                    }
                }
                if !ok {
                    return;
                }
                let us = info.uses.get(&vid(&x)).cloned().unwrap_or_default();
                for n in &us {
                    if let Kind::Name { name, var } = &mut *n.km() {
                        *name = ename.clone();
                        *var = evar.clone();
                    }
                }
                if let Some(ev) = &evar {
                    info.uses
                        .entry(vid(ev))
                        .or_insert_with(Vec::new)
                        .extend(us.iter().cloned());
                }
                info.uses.insert(vid(&x), Vec::new());
                lst.remove(i);
                changed = true;
                deleted = true;
            });
            if !deleted {
                i += 1;
            }
        }
    }
    changed
}

// LeakD - made by prostone

pub fn remove_pure_calls(body: &mut Vec<Node>) -> bool {
    let mut changed = false;
    let mut info = Info::new(body);
    let mut pure: HashMap<usize, Node> = HashMap::new();
    for n in walk_block(body) {
        match &*n.k() {
            Kind::LocalFunction(lf) => {
                if vars_nonempty(&lf.vars) {
                    let v = lf.vars.as_ref().unwrap()[0].clone();
                    if info.assigns.get(&vid(&v)).copied().unwrap_or(0) == 0 && pure_body(&lf.func)
                    {
                        pure.insert(vid(&v), n.clone());
                    }
                }
            }
            Kind::Local(l) => {
                if vars_nonempty(&l.vars)
                    && l.vars.as_ref().unwrap().len() == 1
                    && l.exprs.len() == 1
                    && matches!(&*l.exprs[0].k(), Kind::Function(_))
                {
                    let v = l.vars.as_ref().unwrap()[0].clone();
                    if info.assigns.get(&vid(&v)).copied().unwrap_or(0) == 0
                        && pure_body(&l.exprs[0])
                    {
                        pure.insert(vid(&v), n.clone());
                    }
                }
            }
            _ => {}
        }
    }
    if pure.is_empty() {
        return false;
    }
    for lr in all_list_refs(body) {
        let mut i = 0usize;
        loop {
            if i >= list_len(body, &lr) {
                break;
            }
            let mut deleted = false;
            with_list(body, &lr, &mut |lst| {
                let s = lst[i].clone();
                let mut del = false;
                if let Kind::CallStat { call } = &*s.k() {
                    if let Kind::Call { func, args } = &*call.k() {
                        if let Kind::Name { var: Some(v), .. } = &*func.k() {
                            if pure.contains_key(&vid(v)) && args.iter().all(is_pure_value) {
                                del = true;
                            }
                        }
                    }
                }
                if del {
                    lst.remove(i);
                    deleted = true;
                }
            });
            if deleted {
                changed = true;
            } else {
                i += 1;
            }
        }
    }
    if changed {
        info = Info::new(body);
        for lr in all_list_refs(body) {
            let mut i = 0usize;
            loop {
                if i >= list_len(body, &lr) {
                    break;
                }
                let mut deleted = false;
                with_list(body, &lr, &mut |lst| {
                    let s = lst[i].clone();
                    let v = match &*s.k() {
                        Kind::LocalFunction(lf) => {
                            if vars_nonempty(&lf.vars) && lf.vars.as_ref().unwrap().len() == 1 {
                                Some(lf.vars.as_ref().unwrap()[0].clone())
                            } else {
                                None
                            }
                        }
                        Kind::Local(l) => {
                            if vars_nonempty(&l.vars) && l.vars.as_ref().unwrap().len() == 1 {
                                Some(l.vars.as_ref().unwrap()[0].clone())
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(v) = v {
                        let keep = match pure.get(&vid(&v)) {
                            Some(pn) => Rc::ptr_eq(pn, &s),
                            None => false,
                        };
                        let unused = info
                            .uses
                            .get(&vid(&v))
                            .map(|u| u.is_empty())
                            .unwrap_or(true);
                        if keep && unused {
                            lst.remove(i);
                            deleted = true;
                        }
                    }
                });
                if !deleted {
                    i += 1;
                }
            }
        }
    }
    changed
}

pub fn flatten_else(body: &mut Vec<Node>) -> bool {
    let mut changed = false;
    for lr in all_list_refs(body) {
        let mut i = 0usize;
        loop {
            if i >= list_len(body, &lr) {
                break;
            }
            let mut did = false;
            with_list(body, &lr, &mut |lst| {
                let s = lst[i].clone();
                let rest = match &*s.k() {
                    Kind::If(st) => {
                        let has_else = st.orelse.as_ref().map(|o| !o.is_empty()).unwrap_or(false);
                        let first_no_fall = st
                            .blocks
                            .first()
                            .map(|b| no_fallthrough(b))
                            .unwrap_or(false);
                        if st.tests.len() == 1 && has_else && first_no_fall {
                            st.orelse.clone()
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                if let Some(rest) = rest {
                    if let Kind::If(st) = &mut *s.km() {
                        st.orelse = None;
                    }
                    insert_items(lst, i + 1, rest);
                    did = true;
                }
            });
            if did {
                changed = true;
            }
            i += 1;
        }
    }
    changed
}

fn trim_returns(b: &mut Vec<Node>) {
    while let Some(last) = b.last() {
        let is_empty_return = matches!(&*last.k(), Kind::Return { exprs } if exprs.is_empty());
        if is_empty_return {
            b.pop();
        } else {
            break;
        }
    }
    let last = match b.last() {
        Some(l) => l.clone(),
        None => return,
    };
    if !matches!(&*last.k(), Kind::If(_)) {
        return;
    }
    let _ = if let Kind::If(st) = &mut *last.km() {
        for blk in st.blocks.iter_mut() {
            if blk.len() > 1 {
                if let Some(l) = blk.last() {
                    if matches!(&*l.k(), Kind::Return { exprs } if exprs.is_empty()) {
                        blk.pop();
                    }
                }
            }
        }
        if let Some(blk) = &mut st.orelse {
            if blk.len() > 1 {
                if let Some(l) = blk.last() {
                    if matches!(&*l.k(), Kind::Return { exprs } if exprs.is_empty()) {
                        blk.pop();
                    }
                }
            }
        }
    };
}

pub fn strip_trailing_returns(body: &mut Vec<Node>) {
    let bodies: Vec<Node> = walk_block(body)
        .into_iter()
        .filter(|n| matches!(&*n.k(), Kind::Function(_)))
        .collect();
    trim_returns(body);
    for f in bodies {
        if let Kind::Function(fd) = &mut *f.km() {
            trim_returns(&mut fd.body);
        }
    }
}

fn match_iter_loop(lst: &[Node], i: usize, info: &Info) -> Option<Node> {
    if i + 2 >= lst.len() {
        return None;
    }
    let s0 = &lst[i];
    let s1 = &lst[i + 1];
    let s2 = &lst[i + 2];
    let l0 = local_data(s0)?;
    if !vars_nonempty(&l0.vars) || l0.vars.as_ref().unwrap().len() != 3 || any_attr(&l0.attribs) {
        return None;
    }
    let f = l0.vars.as_ref().unwrap()[0].clone();
    let st = l0.vars.as_ref().unwrap()[1].clone();
    let c = l0.vars.as_ref().unwrap()[2].clone();
    let l1 = local_data(s1)?;
    if !vars_nonempty(&l1.vars) || l1.exprs.len() != 1 {
        return None;
    }
    let ks = l1.vars.as_ref().unwrap().clone();
    let k = ks[0].clone();
    let (call_func, call_args) = as_call(&l1.exprs[0])?;
    if !is_name(&call_func, &f)
        || call_args.len() != 2
        || !is_name(&call_args[0], &st)
        || !is_name(&call_args[1], &c)
    {
        return None;
    }
    let (tests, blocks, orelse) = match &*s2.k() {
        Kind::If(x) => (x.tests.clone(), x.blocks.clone(), x.orelse.clone()),
        _ => return None,
    };
    if tests.len() != 1
        || !orelse.as_ref().map(|o| o.is_empty()).unwrap_or(true)
        || blocks.first().map(|b| b.len() != 1).unwrap_or(true)
    {
        return None;
    }
    let t = &tests[0];
    let (top, tleft, tright) = as_binop(t)?;
    if top != "~=" || !is_name(&tleft, &k) || !is_nil(&tright) {
        return None;
    }
    let rep = &blocks[0][0];
    let (rep_body, rep_cond) = match &*rep.k() {
        Kind::Repeat { body, cond } => (body.clone(), cond.clone()),
        _ => return None,
    };
    if rep_body.is_empty() {
        return None;
    }
    let (uop, uleft, uright) = as_binop(&rep_cond)?;
    if uop != "==" || !is_name(&uleft, &k) || !is_nil(&uright) {
        return None;
    }
    let last = rep_body.last().unwrap();
    let (targets, exprs) = assign_parts(last)?;
    if targets.len() != ks.len() || exprs.len() != 1 {
        return None;
    }
    for (tg, v) in targets.iter().zip(ks.iter()) {
        if !is_name(tg, v) {
            return None;
        }
    }
    let (ncf, ncargs) = as_call(&exprs[0])?;
    if !is_name(&ncf, &f)
        || ncargs.len() != 2
        || !is_name(&ncargs[0], &st)
        || !is_name(&ncargs[1], &k)
    {
        return None;
    }
    let body = rep_body[..rep_body.len() - 1].to_vec();
    if info.assigns.get(&vid(&f)).copied().unwrap_or(0) != 0
        || info.assigns.get(&vid(&st)).copied().unwrap_or(0) != 0
        || info.assigns.get(&vid(&c)).copied().unwrap_or(0) != 0
    {
        return None;
    }
    if info.uses.get(&vid(&f)).map(|u| u.len()).unwrap_or(0) != 2
        || info.uses.get(&vid(&st)).map(|u| u.len()).unwrap_or(0) != 2
        || info.uses.get(&vid(&c)).map(|u| u.len()).unwrap_or(0) != 1
    {
        return None;
    }
    for v in &ks {
        if info.assigns.get(&vid(v)).copied().unwrap_or(0) != 1 {
            return None;
        }
        let r = reads_in(s2, v);
        if r == 0 || info.uses.get(&vid(v)).map(|u| u.len()).unwrap_or(0) != r - 1 {
            return None;
        }
    }
    for n in walk_block(&body) {
        if matches!(
            &*n.k(),
            Kind::Continue | Kind::Goto { .. } | Kind::Label { .. }
        ) {
            return None;
        }
        if matches!(&*n.k(), Kind::Function(_)) && ks.iter().any(|v| reads_in(&n, v) > 0) {
            return None;
        }
    }
    let g = GenFor(
        ks.iter().map(|v| var_name(v)).collect(),
        l0.exprs.clone(),
        body,
    );
    set_genfor_vars(&g, ks);
    Some(g)
}

fn match_iter_once(lst: &[Node], i: usize, info: &Info) -> Option<Node> {
    if i + 2 >= lst.len() {
        return None;
    }
    let s0 = &lst[i];
    let s1 = &lst[i + 1];
    let s2 = &lst[i + 2];
    let l0 = local_data(s0)?;
    if !vars_nonempty(&l0.vars)
        || l0.vars.as_ref().unwrap().len() != 3
        || l0.exprs.len() != 1
        || any_attr(&l0.attribs)
    {
        return None;
    }
    let f = l0.vars.as_ref().unwrap()[0].clone();
    let st = l0.vars.as_ref().unwrap()[1].clone();
    let c = l0.vars.as_ref().unwrap()[2].clone();
    let l1 = local_data(s1)?;
    if !vars_nonempty(&l1.vars) || l1.exprs.len() != 1 || any_attr(&l1.attribs) {
        return None;
    }
    let ks = l1.vars.as_ref().unwrap().clone();
    let k = ks[0].clone();
    let (call_func, call_args) = as_call(&l1.exprs[0])?;
    if !is_name(&call_func, &f)
        || call_args.len() != 2
        || !is_name(&call_args[0], &st)
        || !is_name(&call_args[1], &c)
    {
        return None;
    }
    let (tests, blocks, orelse) = match &*s2.k() {
        Kind::If(x) => (x.tests.clone(), x.blocks.clone(), x.orelse.clone()),
        _ => return None,
    };
    if tests.len() != 1 || !orelse.as_ref().map(|o| o.is_empty()).unwrap_or(true) {
        return None;
    }
    let t = strip_paren(&tests[0]);
    let (top, tleft, tright) = as_binop(&t)?;
    if top != "~=" || !is_name(&tleft, &k) || !is_nil(&tright) {
        return None;
    }
    let body = blocks.first().cloned().unwrap_or_default();
    for v in [&f, &st, &c] {
        if info.refs.get(&vid(v)).copied().unwrap_or(0) != 1 {
            return None;
        }
    }
    for v in &ks {
        if info.assigns.get(&vid(v)).copied().unwrap_or(0) != 0
            || info.refs.get(&vid(v)).copied().unwrap_or(0) != reads_in(s2, v) as i64
        {
            return None;
        }
    }
    if has_own_jump(&body) {
        return None;
    }
    let mut new_body = body;
    if !no_fallthrough(&new_body) {
        new_body.push(Break());
    }
    let g = GenFor(
        ks.iter().map(|v| var_name(v)).collect(),
        l0.exprs.clone(),
        new_body,
    );
    set_genfor_vars(&g, ks);
    Some(g)
}

// leakd.fr

pub fn recover_generic_for(body: &mut Vec<Node>) -> bool {
    let mut changed = false;
    let mut info = Info::new(body);
    for lr in all_list_refs(body) {
        let mut i = 0usize;
        loop {
            if i >= list_len(body, &lr) {
                break;
            }
            let mut matched = false;
            with_list(body, &lr, &mut |lst| {
                let mut g = match_iter_loop(lst, i, &info);
                if g.is_none() {
                    g = match_iter_once(lst, i, &info);
                }
                if let Some(g) = g {
                    if i + 3 <= lst.len() {
                        replace_range(lst, i, i + 3, vec![g]);
                        matched = true;
                    }
                }
            });
            if matched {
                changed = true;
                info = Info::new(body);
            }
            i += 1;
        }
    }
    changed
}

fn num_value(e: &Node) -> Option<Num> {
    let e = strip_paren(e);
    if let Some((op, operand)) = as_unop(&e) {
        if op == "-" {
            let inner = strip_paren(&operand);
            return as_number(&inner).map(|v| v.negate());
        }
        return None;
    }
    as_number(&e)
}

fn same_bound(e: &Node, var: Option<&Var>, lit: Option<&Num>) -> bool {
    let e = strip_paren(e);
    if let Some(v) = var {
        if is_name(&e, v) {
            return true;
        }
    }
    if let Some(l) = lit {
        if let Some(nv) = num_value(&e) {
            return num_eq(&nv, l);
        }
    }
    false
}

fn same_start(e: &Node, i: &Var, s_lit: Option<&Num>, start: &Node) -> bool {
    let e = strip_paren(e);
    if is_name(&e, i) {
        return true;
    }
    if let Some(sl) = s_lit {
        if let Some(nv) = num_value(&e) {
            return num_eq(&nv, sl);
        }
    }
    let st = strip_paren(start);
    if let Kind::Name { var: Some(v), .. } = &*st.k() {
        return is_name(&e, v);
    }
    false
}

struct NumForMatch {
    nf: Node,
    start_decl: usize,
    lim_decl: Option<usize>,
}

fn match_num_for(lst: &[Node], j: usize, info: &Info) -> Option<NumForMatch> {
    let s = lst.get(j)?;
    let mut guard: Option<Node> = None;
    let mut nan_guard: Option<Node> = None;
    let rep: Node;
    match &*s.k() {
        Kind::If(st) => {
            if st.tests.len() != 1
                || !st.orelse.as_ref().map(|o| o.is_empty()).unwrap_or(true)
                || st.blocks.first().map(|b| b.len() != 1).unwrap_or(true)
            {
                return None;
            }
            let first = st.blocks[0][0].clone();
            if matches!(&*first.k(), Kind::Repeat { .. }) {
                guard = Some(strip_paren(&st.tests[0]));
                rep = first;
            } else {
                let inner_data = match &*first.k() {
                    Kind::If(inner) => Some((
                        inner.tests.clone(),
                        inner.blocks.clone(),
                        inner.orelse.clone(),
                    )),
                    _ => None,
                };
                let (inner_tests, inner_blocks, inner_orelse) = match inner_data {
                    Some(x) => x,
                    None => return None,
                };
                if inner_tests.len() != 1
                    || !inner_orelse.as_ref().map(|o| o.is_empty()).unwrap_or(true)
                    || inner_blocks.first().map(|b| b.len() != 1).unwrap_or(true)
                {
                    return None;
                }
                let inner_first = inner_blocks[0][0].clone();
                if !matches!(&*inner_first.k(), Kind::Repeat { .. }) {
                    return None;
                }
                nan_guard = Some(strip_paren(&st.tests[0]));
                guard = Some(strip_paren(&inner_tests[0]));
                rep = inner_first;
            }
        }
        Kind::Repeat { .. } => {
            rep = s.clone();
        }
        _ => return None,
    }
    let (body, cond) = match &*rep.k() {
        Kind::Repeat { body, cond } => (body.clone(), cond.clone()),
        _ => return None,
    };
    if body.is_empty() {
        return None;
    }
    let inc = body.last().unwrap().clone();
    let (inc_targets, inc_exprs) = assign_parts(&inc)?;
    if inc_targets.len() != 1 || inc_exprs.len() != 1 {
        return None;
    }
    let i = match &*inc_targets[0].k() {
        Kind::Name { var: Some(v), .. } => v.clone(),
        _ => return None,
    };
    let e = strip_paren(&inc_exprs[0]);
    let (op, left, right) = as_binop(&e)?;
    if (op != "+" && op != "-") || !is_name(&left, &i) {
        return None;
    }
    let mut step = match num_value(&right) {
        Some(v) => v,
        None => return None,
    };
    if step.is_zero() || num_is_nan(&step) {
        return None;
    }
    if op == "-" {
        step = step.negate();
    }
    let mut c = cond;
    if let Some((uop, operand)) = as_unop(&c) {
        if uop != "not" {
            return None;
        }
        let inner = strip_paren(&operand);
        if !matches!(&*inner.k(), Kind::BinOp { op, .. } if *op == "<=") {
            return None;
        }
        c = inner;
    } else {
        match as_binop(&c) {
            Some((bop, bl, br)) if bop == ">" => {
                c = BinOp("<=", bl, br);
            }
            Some((bop, bl, br)) if bop == "<" => {
                c = BinOp("<=", br, bl);
            }
            _ => return None,
        }
    }
    let step_pos = step.as_f64() > 0.0;
    let (cop, cl, cr) = as_binop(&c)?;
    if cop != "<=" {
        return None;
    }
    let lim: Node;
    if step_pos {
        if !is_name(&cl, &i) {
            return None;
        }
        lim = strip_paren(&cr);
    } else {
        if !is_name(&cr, &i) {
            return None;
        }
        lim = strip_paren(&cl);
    }
    let mut lv: Option<Var> = None;
    match &*lim.k() {
        Kind::Name { var: Some(v), .. } if !Rc::ptr_eq(v, &i) => {
            lv = Some(v.clone());
            if info.assigns.get(&vid(v)).copied().unwrap_or(0) != 0 {
                return None;
            }
        }
        _ => {
            if num_value(&lim).is_none() {
                return None;
            }
        }
    }
    if info.assigns.get(&vid(&i)).copied().unwrap_or(0) != 1 {
        return None;
    }
    if info.refs.get(&vid(&i)).copied().unwrap_or(0) != reads_in(s, &i) as i64 {
        return None;
    }
    for n in walk(s) {
        if matches!(&*n.k(), Kind::Function(_)) && reads_in(&n, &i) > 0 {
            return None;
        }
    }
    if has_own_continue(&body[..body.len() - 1]) {
        return None;
    }
    let mut k: isize = j as isize - 1;
    let mut lim_decl: Option<usize> = None;
    if let Some(lvv) = &lv {
        if k >= 0 {
            let kk = k as usize;
            if let Some(ld) = local_data(&lst[kk]) {
                if local_single_var(&ld, lvv)
                    && ld.exprs.len() == 1
                    && !any_attr(&ld.attribs)
                    && info.refs.get(&vid(lvv)).copied().unwrap_or(0) == reads_in(s, lvv) as i64
                {
                    lim_decl = Some(kk);
                    k -= 1;
                }
            }
        }
    }
    let mut start_decl: Option<usize> = None;
    while k >= 0 {
        let d = &lst[k as usize];
        let ld = local_data(d);
        let mut is_start = false;
        if let Some(ld) = &ld {
            if local_single_var(ld, &i) {
                is_start = true;
                if ld.exprs.len() == 1 && !any_attr(&ld.attribs) {
                    start_decl = Some(k as usize);
                }
            }
        }
        if is_start {
            break;
        }
        k -= 1;
    }
    let start_decl = start_decl?;
    if lim_decl.is_none() {
        if let Some(lvv) = &lv {
            if start_decl > 0 {
                if let Some(ld) = local_data(&lst[start_decl - 1]) {
                    if local_single_var(&ld, lvv)
                        && ld.exprs.len() == 1
                        && !any_attr(&ld.attribs)
                        && info.refs.get(&vid(lvv)).copied().unwrap_or(0) == reads_in(s, lvv) as i64
                    {
                        lim_decl = Some(start_decl - 1);
                    }
                }
            }
        }
    }
    let start = local_data(&lst[start_decl])?.exprs[0].clone();
    let anchor: isize = match lim_decl {
        Some(ld) => ld as isize,
        None => j as isize,
    } - 1;
    if start_decl as isize != anchor && num_value(&start).is_none() {
        return None;
    }
    let s_lit = num_value(&start);
    let mut l_lit = num_value(&lim);
    if let Some(ld) = lim_decl {
        l_lit = num_value(&local_data(&lst[ld])?.exprs[0]);
    }
    if let Some(g0) = &guard {
        let mut g = g0.clone();
        if let Some((uop, operand)) = as_unop(&g) {
            if uop == "not" {
                let inner = strip_paren(&operand);
                match as_binop(&inner) {
                    Some((gop, gl, gr)) if gop == ">" => g = BinOp("<=", gl, gr),
                    Some((gop, gl, gr)) if gop == "<" => g = BinOp("<=", gr, gl),
                    _ => return None,
                }
            }
        }
        let (gop, gl, gr) = as_binop(&g)?;
        if gop != "<=" {
            return None;
        }
        let (lo, hi) = if step_pos { (gl, gr) } else { (gr, gl) };
        if !same_start(&lo, &i, s_lit.as_ref(), &start)
            || !same_bound(&hi, lv.as_ref(), l_lit.as_ref())
        {
            return None;
        }
    }
    if let Some(ng) = &nan_guard {
        let (nop, nl, nr) = as_binop(ng)?;
        if nop != "==" {
            return None;
        }
        if !same_bound(&nl, lv.as_ref(), l_lit.as_ref())
            || !same_bound(&nr, lv.as_ref(), l_lit.as_ref())
        {
            return None;
        }
    } else {
        let (Some(sl), Some(ll)) = (s_lit, l_lit) else {
            return None;
        };
        if !(if step_pos {
            num_le(&sl, &ll)
        } else {
            num_le(&ll, &sl)
        }) {
            return None;
        }
    }
    let mut limit = match lim_decl {
        Some(ld) => local_data(&lst[ld])
            .map(|d| d.exprs[0].clone())
            .unwrap_or_else(|| lim.clone()),
        None => lim.clone(),
    };
    if let (Some(_), Some(lvv)) = (lim_decl, &lv) {
        if body[..body.len() - 1]
            .iter()
            .any(|st| reads_in(st, lvv) > 0)
        {
            limit = lim.clone();
            lim_decl = None;
        }
    }
    let step_node = if num_eq(&step, &Num::Int(Int128::from_i128(1))) {
        None
    } else {
        Some(Number(step))
    };
    let nf = NumFor(
        &var_name(&i),
        start,
        limit,
        step_node,
        body[..body.len() - 1].to_vec(),
    );
    set_numfor_vars(&nf, vec![i]);
    Some(NumForMatch {
        nf,
        start_decl,
        lim_decl,
    })
}

pub fn recover_numeric_for(body: &mut Vec<Node>) -> bool {
    let mut changed = false;
    let mut info = Info::new(body);
    for lr in all_list_refs(body) {
        let mut j = 0usize;
        loop {
            if j >= list_len(body, &lr) {
                break;
            }
            let mut matched = false;
            let mut deletions = 0usize;
            with_list(body, &lr, &mut |lst| {
                if let Some(m) = match_num_for(lst, j, &info) {
                    lst[j] = m.nf;
                    let mut dels: Vec<usize> = vec![m.start_decl];
                    if let Some(ld) = m.lim_decl {
                        dels.push(ld);
                    }
                    dels.sort();
                    for &k in dels.iter().rev() {
                        if k < lst.len() {
                            lst.remove(k);
                        }
                    }
                    matched = true;
                    deletions = dels.len();
                }
            });
            if matched {
                changed = true;
                info = Info::new(body);
                j = (j + 1).saturating_sub(deletions);
            } else {
                j += 1;
            }
        }
    }
    changed
}

// leakd.fr - by prostone

fn nots(e: &Node) -> usize {
    walk(e)
        .iter()
        .filter(|n| matches!(&*n.k(), Kind::UnOp { op, .. } if *op == "not"))
        .count()
}

fn cond_neg(e: &Node) -> Node {
    let e = strip_paren(e);
    let out = match &*e.k() {
        Kind::UnOp { op, operand } if *op == "not" => cond(operand),
        Kind::BinOp { op, left, right } if *op == "and" || *op == "or" => {
            let newop = if *op == "and" { "or" } else { "and" };
            let l = cond_neg(left);
            let r = cond_neg(right);
            BinOp(newop, l, r)
        }
        Kind::BinOp { op, left, right } if *op == "==" || *op == "~=" => {
            let newop = if *op == "==" { "~=" } else { "==" };
            BinOp(newop, left.clone(), right.clone())
        }
        _ => UnOp("not", e.clone()),
    };
    out
}

fn cond(e: &Node) -> Node {
    let s = strip_paren(e);
    if let Some((op, operand)) = as_unop(&s) {
        if op == "not" {
            let alt = cond_neg(&operand);
            if nots(&alt) < nots(&s) {
                return alt;
            }
            return s;
        }
        return e.clone();
    }
    if let Some((op, left, right)) = as_binop(&s) {
        if op == "and" || op == "or" {
            let l = cond(&left);
            let r = cond(&right);
            if Rc::ptr_eq(&l, &left) && Rc::ptr_eq(&r, &right) {
                return e.clone();
            }
            return BinOp(&op, l, r);
        }
    }
    e.clone()
}

pub fn simplify_conditions(body: &mut Vec<Node>) -> bool {
    let mut changed = false;
    for n in walk_block(body) {
        enum Act {
            None,
            Tests(Vec<Node>),
            Cond(Node),
        }
        let act = match &*n.k() {
            Kind::If(st) => {
                let new: Vec<Node> = st.tests.iter().map(|c| cond(c)).collect();
                if new
                    .iter()
                    .zip(st.tests.iter())
                    .any(|(a, b)| !Rc::ptr_eq(a, b))
                {
                    Act::Tests(new)
                } else {
                    Act::None
                }
            }
            Kind::While { cond: c, .. } | Kind::Repeat { cond: c, .. } => {
                let nc = cond(c);
                if !Rc::ptr_eq(&nc, c) {
                    Act::Cond(nc)
                } else {
                    Act::None
                }
            }
            _ => Act::None,
        };
        match act {
            Act::Tests(t) => {
                if let Kind::If(st) = &mut *n.km() {
                    st.tests = t;
                    changed = true;
                }
            }
            Act::Cond(c) => {
                let mut done = false;
                match &mut *n.km() {
                    Kind::While { cond, .. } => {
                        *cond = c;
                        done = true;
                    }
                    Kind::Repeat { cond, .. } => {
                        *cond = c;
                        done = true;
                    }
                    _ => {}
                }
                if done {
                    changed = true;
                }
            }
            Act::None => {}
        }
    }
    changed
}

const MATH_NUMERIC: [&str; 17] = [
    "random", "floor", "ceil", "abs", "max", "min", "clamp", "round", "sqrt", "fmod", "pow", "exp",
    "log", "sin", "cos", "tan", "sign",
];

fn math_numeric(name: &str) -> bool {
    MATH_NUMERIC.contains(&name) || name == "noise" || name == "modf"
}

fn numeric(e: &Node, info: &Info, inits: &HashMap<usize, Node>, depth: usize) -> bool {
    let e = strip_paren(e);
    if matches!(&*e.k(), Kind::Number(_)) {
        return true;
    }
    if depth > 8 {
        return false;
    }
    if let Some((op, operand)) = as_unop(&e) {
        return op == "#" || (op == "-" && numeric(&operand, info, inits, depth + 1));
    }
    if let Some((op, left, right)) = as_binop(&e) {
        if matches!(op.as_str(), "+" | "-" | "*" | "/" | "%" | "^" | "//") {
            return numeric(&left, info, inits, depth + 1)
                && numeric(&right, info, inits, depth + 1);
        }
        return false;
    }
    if let Some((func, _args)) = as_call(&e) {
        if let Some((obj, key)) = as_index(&func) {
            if let Kind::Name { name, var: None } = &*obj.k() {
                if &**name == "math"
                    && as_str(&key).map(|s| math_numeric(&s)).unwrap_or(false)
                    && info.global_stable("math")
                {
                    return true;
                }
            }
        }
        return false;
    }
    if let Kind::Name { var: Some(v), .. } = &*e.k() {
        if info.assigns.get(&vid(v)).copied().unwrap_or(0) == 0 {
            if let Some(init) = inits.get(&vid(v)) {
                return numeric(init, info, inits, depth + 1);
            }
        }
    }
    false
}

fn numeric_inits(body: &[Node]) -> HashMap<usize, Node> {
    let mut inits: HashMap<usize, Node> = HashMap::new();
    for n in walk_block(body) {
        match &*n.k() {
            Kind::Local(l) => {
                if vars_nonempty(&l.vars) && l.vars.as_ref().unwrap().len() == l.exprs.len() {
                    for (v, e) in l.vars.as_ref().unwrap().iter().zip(l.exprs.iter()) {
                        inits.insert(vid(v), e.clone());
                    }
                }
            }
            Kind::NumFor(st) => {
                if vars_nonempty(&st.vars) {
                    inits.insert(
                        vid(&st.vars.as_ref().unwrap()[0]),
                        Number(Num::Int(Int128::from_i128(0))),
                    );
                }
            }
            _ => {}
        }
    }
    inits
}

pub fn strip_for_tonumber(body: &mut Vec<Node>) -> bool {
    let info = Info::new(body);
    let inits = numeric_inits(body);
    let mut changed = false;
    for n in walk_block(body) {
        if !matches!(&*n.k(), Kind::NumFor(_)) {
            continue;
        }
        for field in 0..3usize {
            let e = match &*n.k() {
                Kind::NumFor(st) => match field {
                    0 => Some(st.start.clone()),
                    1 => Some(st.stop.clone()),
                    2 => st.step.clone(),
                    _ => None,
                },
                _ => None,
            };
            let e = match e {
                Some(e) => e,
                None => continue,
            };
            let replacement = match &*e.k() {
                Kind::Call { func, args } => {
                    if let Kind::Name { name, var: None } = &*func.k() {
                        if &**name == "tonumber"
                            && args.len() == 1
                            && info.global_stable("tonumber")
                            && numeric(&args[0], &info, &inits, 0)
                        {
                            Some(args[0].clone())
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(r) = replacement {
                if let Kind::NumFor(st) = &mut *n.km() {
                    match field {
                        0 => st.start = r,
                        1 => st.stop = r,
                        2 => st.step = Some(r),
                        _ => {}
                    }
                }
                changed = true;
            }
        }
    }
    changed
}

const STRING_RESULT: [&str; 6] = ["lower", "upper", "sub", "rep", "reverse", "format"];
const STRING_PURE: [&str; 7] = ["find", "match", "len", "lower", "upper", "sub", "byte"];

fn string_fn(e: &Node, info: &Info) -> Option<String> {
    let func = match &*e.k() {
        Kind::Call { func, .. } => func.clone(),
        _ => return None,
    };
    if let Some((obj, key)) = as_index(&func) {
        if let Kind::Name { name, var: None } = &*obj.k() {
            if &**name == "string" && info.global_stable("string") {
                return as_str(&key);
            }
        }
    }
    None
}

fn known_string(e: &Node, info: &Info, depth: usize) -> bool {
    let e = strip_paren(e);
    if matches!(&*e.k(), Kind::Str(_)) {
        return true;
    }
    if depth > 6 {
        return false;
    }
    if matches!(&*e.k(), Kind::Call { .. }) {
        if let Some(f) = string_fn(&e, info) {
            return STRING_RESULT.contains(&f.as_str());
        }
        return false;
    }
    if let Kind::Name { var: Some(v), .. } = &*e.k() {
        if info.assigns.get(&vid(v)).copied().unwrap_or(0) == 0 {
            if let Some(init) = info.inits.get(&vid(v)) {
                return known_string(init, info, depth + 1);
            }
        }
    }
    false
}

fn pure_string_call(e: &Node, info: &Info) -> bool {
    let (_, args) = match &*e.k() {
        Kind::Call { func, args } => (func.clone(), args.clone()),
        _ => return false,
    };
    let fname = match string_fn(e, info) {
        Some(f) => f,
        None => return false,
    };
    if !STRING_PURE.contains(&fname.as_str()) || args.is_empty() {
        return false;
    }
    if !known_string(&args[0], info, 0) {
        return false;
    }
    for a in &args[1..] {
        if matches!(&*a.k(), Kind::Number(_)) {
            continue;
        }
        if fname == "find" || fname == "match" {
            if let Kind::Str(s) = &*a.k() {
                if s.chars().all(|c| c.is_ascii_alphanumeric() || c == ' ') {
                    continue;
                }
            }
        }
        return false;
    }
    true
}

fn pure_lib(name: &str) -> Option<&'static [&'static str]> {
    match name {
        "math" => Some(&["random", "randomseed"]),
        "bit32" => Some(&[]),
        "string" => Some(&["gsub"]),
        "utf8" => Some(&[]),
        _ => None,
    }
}

const PURE_GLOBALS: [&str; 7] = [
    "type", "typeof", "tonumber", "select", "rawget", "rawequal", "rawlen",
];

fn pure_builtin(e: &Node, info: &Info) -> bool {
    let func = match &*e.k() {
        Kind::Call { func, .. } => func.clone(),
        _ => return false,
    };
    let out = match &*func.k() {
        Kind::Name { name, var: None } => {
            PURE_GLOBALS.contains(&&**name) && info.global_inert(name)
        }
        Kind::Index { obj, key } => {
            if let Kind::Name { name, var: None } = &*obj.k() {
                if let Kind::Str(s) = &*key.k() {
                    if let Some(excluded) = pure_lib(name) {
                        return !excluded.contains(&s.as_ref()) && info.global_inert(name);
                    }
                }
            }
            false
        }
        _ => false,
    };
    out
}

fn removable(e: &Node, info: Option<&Info>) -> bool {
    if is_literal(e) {
        return true;
    }
    match &*e.k() {
        Kind::Vararg | Kind::Function(_) => true,
        Kind::Name { name, var } => var.is_some() || ENV_NAMES.contains(&&**name),
        Kind::Paren { expr } => removable(expr, info),
        Kind::UnOp { op, operand } => *op == "not" && removable(operand, info),
        Kind::BinOp { op, left, right } => {
            if *op == "and" || *op == "or" {
                removable(left, info) && removable(right, info)
            } else if (*op == "==" || *op == "~=") && (is_literal(left) || is_literal(right)) {
                removable(left, info) && removable(right, info)
            } else {
                false
            }
        }
        Kind::Call { .. } => info.map(|i| pure_string_call(e, i)).unwrap_or(false),
        Kind::Table(fields) => fields.iter().all(|Field(kind, k, v)| {
            (*kind != FieldKind::Expr
                || (expr_key_literal(k) && !k.as_ref().map(|n| is_nil(n)).unwrap_or(true)))
                && removable(v, info)
        }),
        _ => false,
    }
}

fn discard(e: &Node) -> Node {
    let v = mkvar("_", "local");
    let mut inf = VarInfo::default();
    inf.orig = Some(v.clone());
    inf.discard = true;
    v.borrow_mut().info = Some(Box::new(inf));
    let n = Local(vec!["_".to_string()], vec![e.clone()], None);
    set_local_vars(&n, vec![v]);
    n
}

fn is_discard(s: &Node) -> bool {
    if let Kind::Local(l) = &*s.k() {
        if let Some(vars) = &l.vars {
            if vars.len() == 1 {
                let d = vars[0].borrow();
                return d.info.as_ref().map(|i| i.discard).unwrap_or(false);
            }
        }
    }
    false
}

// prostone - leakd.fr

fn effect_stmts_children(e: &Node, info: &Info) -> Vec<Node> {
    let mut out = Vec::new();
    for c in e.k().children() {
        out.extend(effect_stmts(&c, info));
    }
    out
}

fn effect_stmts(e: &Node, info: &Info) -> Vec<Node> {
    if removable(e, Some(info)) {
        return Vec::new();
    }
    match &*e.k() {
        Kind::Paren { expr } => effect_stmts(expr, info),
        Kind::Call { args, .. } => {
            if pure_builtin(e, info) {
                let mut out = Vec::new();
                for a in args.iter() {
                    out.extend(effect_stmts(a, info));
                }
                return out;
            }
            vec![CallStat(e.clone())]
        }
        Kind::Method { .. } => vec![CallStat(e.clone())],
        Kind::Table(fields) => {
            let mut out = Vec::new();
            for Field(kind, k, v) in fields {
                if *kind == FieldKind::Expr {
                    if let Some(k) = k {
                        out.extend(effect_stmts(k, info));
                    }
                    out.extend(effect_stmts(v, info));
                } else {
                    out.extend(effect_stmts(v, info));
                }
            }
            out
        }
        Kind::UnOp { op, operand } => {
            if *op == "not" {
                effect_stmts(operand, info)
            } else {
                effect_stmts_children(e, info)
            }
        }
        Kind::BinOp { op, left, right } => {
            if (*op == "==" || *op == "~=") && (is_literal(left) || is_literal(right)) {
                let mut out = effect_stmts(left, info);
                out.extend(effect_stmts(right, info));
                out
            } else if *op == "and" || *op == "or" {
                let r = effect_stmts(right, info);
                if r.is_empty() {
                    return effect_stmts(left, info);
                }
                let c = if *op == "and" {
                    left.clone()
                } else {
                    cond_neg(left)
                };
                vec![If(vec![c], vec![r], None)]
            } else {
                effect_stmts_children(e, info)
            }
        }
        Kind::IfExpr { .. } => vec![discard(e)],
        _ => effect_stmts_children(e, info),
    }
}

pub fn prune_unread(body: &mut Vec<Node>) -> bool {
    let info = Info::new(body);
    let nodes = walk_block(body);
    let mut targets: HashSet<u64> = HashSet::new();
    for n in &nodes {
        match &*n.k() {
            Kind::Assign { targets: t, .. } => {
                for tg in t.iter() {
                    if matches!(&*tg.k(), Kind::Name { .. }) {
                        targets.insert(tg.id);
                    }
                }
            }
            Kind::CompoundAssign { target, .. } => {
                if matches!(&*target.k(), Kind::Name { .. }) {
                    targets.insert(target.id);
                }
            }
            Kind::FunctionStat { target, .. } => {
                if matches!(&*target.k(), Kind::Name { .. }) {
                    targets.insert(target.id);
                }
            }
            _ => {}
        }
    }
    let mut reads: HashSet<usize> = HashSet::new();
    for n in &nodes {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if !targets.contains(&n.id) {
                reads.insert(vid(v));
            }
        }
    }
    let mut pinned: HashSet<usize> = HashSet::new();
    for n in &nodes {
        match &*n.k() {
            Kind::Local(l) => {
                if vars_nonempty(&l.vars) {
                    let vs = l.vars.as_ref().unwrap();
                    if !l.exprs.is_empty()
                        && (any_attr(&l.attribs) || vs.iter().any(|v| reads.contains(&vid(v))))
                    {
                        for v in vs {
                            pinned.insert(vid(v));
                        }
                    } else if any_attr(&l.attribs) {
                        for v in vs {
                            pinned.insert(vid(v));
                        }
                    }
                }
            }
            Kind::Assign { targets: t, .. } => {
                if t.len() > 1 {
                    for tg in t.iter() {
                        if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                            pinned.insert(vid(v));
                        }
                    }
                }
            }
            Kind::CompoundAssign { target, .. } => {
                if let Kind::Name { var: Some(v), .. } = &*target.k() {
                    pinned.insert(vid(v));
                }
            }
            Kind::NumFor(st) => {
                if vars_nonempty(&st.vars) {
                    for v in st.vars.as_ref().unwrap() {
                        pinned.insert(vid(v));
                    }
                }
            }
            Kind::GenFor(st) => {
                if vars_nonempty(&st.vars) {
                    for v in st.vars.as_ref().unwrap() {
                        pinned.insert(vid(v));
                    }
                }
            }
            Kind::Function(fd) => {
                if let Some(pv) = &fd.pvars {
                    if !pv.is_empty() {
                        for v in pv {
                            pinned.insert(vid(v));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let dead = |v: &Var| {
        let id = vid(v);
        !reads.contains(&id) && !pinned.contains(&id)
    };
    let mut changed = false;
    for lr in all_list_refs(body) {
        let mut i = 0usize;
        loop {
            if i >= list_len(body, &lr) {
                break;
            }
            let advance = with_list(body, &lr, &mut |lst| -> bool {
                let s = lst[i].clone();
                if is_discard(&s) {
                    return true;
                }
                let is_local = matches!(&*s.k(), Kind::Local(_));
                if is_local {
                    if let Some(ld) = local_data(&s) {
                        if vars_nonempty(&ld.vars) {
                            let vars = ld.vars.as_ref().unwrap();
                            let all_dead = vars.iter().all(|v| dead(v));
                            if all_dead {
                                let new: Vec<Node> = ld
                                    .exprs
                                    .iter()
                                    .flat_map(|e| effect_stmts(e, &info))
                                    .collect();
                                replace_range(lst, i, i + 1, new);
                                changed = true;
                                return false;
                            }
                            if ld.exprs.is_empty() && vars.iter().any(|v| dead(v)) {
                                let keep: Vec<usize> =
                                    (0..vars.len()).filter(|&k| !dead(&vars[k])).collect();
                                let names: Vec<String> =
                                    keep.iter().map(|&k| ld.names[k].clone()).collect();
                                let kept_vars: Vec<Var> =
                                    keep.iter().map(|&k| vars[k].clone()).collect();
                                let kept_attr = match &ld.attribs {
                                    Some(a) if !a.is_empty() => {
                                        Some(keep.iter().map(|&k| a[k].clone()).collect())
                                    }
                                    other => other.clone(),
                                };
                                if let Kind::Local(lm) = &mut *s.km() {
                                    lm.names = names;
                                    lm.vars = Some(kept_vars);
                                    lm.attribs = kept_attr;
                                }
                                changed = true;
                                return false;
                            }
                        }
                    }
                }
                let mut new: Option<Vec<Node>> = None;
                let mut pop_tail = false;
                match &*s.k() {
                    Kind::LocalFunction(lf) => {
                        if vars_nonempty(&lf.vars) && dead(&lf.vars.as_ref().unwrap()[0]) {
                            new = Some(Vec::new());
                        }
                    }
                    Kind::Assign { targets: t, exprs } => {
                        if t.len() == 1 {
                            if let Kind::Name { var: Some(v), .. } = &*t[0].k() {
                                if dead(v) {
                                    new = Some(effect_stmts(&exprs[0], &info));
                                }
                            }
                        }
                    }
                    Kind::FunctionStat { target, .. } => {
                        if let Kind::Name { var: Some(v), .. } = &*target.k() {
                            if dead(v) {
                                new = Some(Vec::new());
                            }
                        }
                    }
                    Kind::If(st) => {
                        let no_else = st.orelse.as_ref().map(|o| o.is_empty()).unwrap_or(true);
                        if st.tests.len() == 1
                            && st.blocks.first().map(|b| b.is_empty()).unwrap_or(false)
                            && no_else
                        {
                            new = Some(effect_stmts(&st.tests[0], &info));
                        } else if st.tests.len() > 1
                            && st.blocks.last().map(|b| b.is_empty()).unwrap_or(false)
                            && no_else
                            && removable(&st.tests[st.tests.len() - 1], Some(&info))
                        {
                            pop_tail = true;
                        }
                    }
                    _ => {}
                }
                if pop_tail {
                    if let Kind::If(sm) = &mut *s.km() {
                        sm.tests.pop();
                        sm.blocks.pop();
                    }
                    changed = true;
                    return false;
                }
                if let Some(new) = new {
                    replace_range(lst, i, i + 1, new);
                    changed = true;
                    return false;
                }
                true
            });
            if advance.unwrap_or(true) {
                i += 1;
            }
        }
    }
    changed
}

fn is_string_char(e: &Node) -> bool {
    if let Some((obj, key)) = as_index(e) {
        if let Kind::Name { name, var: None } = &*obj.k() {
            if &**name == "string" {
                return as_str(&key).as_deref() == Some("char");
            }
        }
    }
    false
}

fn fold_string_char_call(e: &Node, aliases: &HashSet<usize>, info: &Info) -> Option<Node> {
    let (func, args) = as_call(e)?;
    let ok_fn = match &*func.k() {
        Kind::Name { var, .. } => match var {
            Some(v) => aliases.contains(&vid(v)),
            None => false,
        },
        _ => is_string_char(&func) && info.global_stable("string"),
    };
    if !ok_fn {
        return None;
    }
    let mut bytes: Vec<u8> = Vec::new();
    for a in &args {
        let n = as_number(a)?;
        let f = n.as_f64();
        if !(f.is_finite() && f.fract() == 0.0) {
            return None;
        }
        if !(f >= 0.0 && f <= 255.0) {
            return None;
        }
        bytes.push(f as u8);
    }
    Some(crate::syntax::ast::String(
        &crate::common::py::latin1_to_string(&bytes),
    ))
}

pub fn fold_string_char(body: &mut Vec<Node>) -> bool {
    let info = Info::new(body);
    let mut aliases: HashSet<usize> = HashSet::new();
    let mut early = true;
    let top: Vec<Node> = body.clone();
    for s in &top {
        let ld = local_data(s);
        if let Some(ld) = &ld {
            if ld.vars.as_ref().map(|v| v.len() == 1).unwrap_or(false)
                && ld.exprs.len() == 1
                && is_string_char(&ld.exprs[0])
            {
                let v = &ld.vars.as_ref().unwrap()[0];
                if info.assigns.get(&vid(v)).copied().unwrap_or(0) == 0
                    && (early || info.global_stable("string"))
                {
                    aliases.insert(vid(v));
                }
            }
        }
        let early_shape = match &ld {
            Some(l) => l.exprs.iter().all(|e| {
                is_literal(e) || matches!(&*e.k(), Kind::Index { .. } | Kind::Name { .. })
            }),
            None => false,
        };
        if !early_shape {
            early = false;
        }
    }
    let mut changed = false;
    for lr in all_list_refs(body) {
        let stats = read_list(body, &lr);
        for s in &stats {
            let mut rw = |e: &Node| -> Option<Node> {
                let r = fold_string_char_call(e, &aliases, &info);
                if r.is_some() {
                    changed = true;
                }
                r
            };
            rewrite_stat(s, &mut rw);
        }
    }
    changed
}

fn stable_numeric(e: &Node, info: &Info, inits: &HashMap<usize, Node>) -> bool {
    let e = strip_paren(e);
    if matches!(&*e.k(), Kind::Number(_)) {
        return true;
    }
    let out = match &*e.k() {
        Kind::Name { var: Some(v), .. } => {
            info.assigns.get(&vid(v)).copied().unwrap_or(0) == 0 && numeric(&e, info, inits, 0)
        }
        Kind::UnOp { op, operand } if *op == "-" => stable_numeric(operand, info, inits),
        Kind::BinOp { op, left, right }
            if matches!(op.as_str(), "+" | "-" | "*" | "/" | "%" | "^" | "//") =>
        {
            stable_numeric(left, info, inits) && stable_numeric(right, info, inits)
        }
        _ => false,
    };
    out
}

pub fn inline_numeric_temps(body: &mut Vec<Node>) -> bool {
    let info = Info::new(body);
    let inits = numeric_inits(body);
    let mut repl: HashMap<u64, Node> = HashMap::new();
    let mut drop: HashSet<u64> = HashSet::new();
    for lr in all_list_refs(body) {
        for s in read_list(body, &lr) {
            let ld = match local_data(&s) {
                Some(x) => x,
                None => continue,
            };
            let vars = match &ld.vars {
                Some(v) if v.len() == 1 => v,
                _ => continue,
            };
            if ld.exprs.len() != 1 || any_attr(&ld.attribs) {
                continue;
            }
            let x = vars[0].clone();
            let e = ld.exprs[0].clone();
            let us = info.uses.get(&vid(&x)).cloned().unwrap_or_default();
            if info.assigns.get(&vid(&x)).copied().unwrap_or(0) == 0
                && info.refs.get(&vid(&x)).copied().unwrap_or(0) == 1
                && us.len() == 1
                && !matches!(&*strip_paren(&e).k(), Kind::Number(_))
                && stable_numeric(&e, &info, &inits)
                && !walk(&e).iter().any(|n| repl.contains_key(&n.id))
            {
                repl.insert(us[0].id, e);
                drop.insert(s.id);
            }
        }
    }
    if repl.is_empty() {
        return false;
    }
    {
        let mut rw = |n: &Node| -> Option<Node> { repl.get(&n.id).map(|r| fresh_copy(r)) };
        rewrite_block(body, &mut rw);
    }
    for lr in all_list_refs(body) {
        with_list(body, &lr, &mut |lst| {
            lst.retain(|s| !drop.contains(&s.id));
        });
    }
    true
}

// Made by prostone - leakd.fr

fn read_expr(e: &Node) -> bool {
    let e = strip_paren(e);
    let out = match &*e.k() {
        Kind::Name { var, .. } => var.is_some(),
        Kind::Index { obj, key } => {
            matches!(&*obj.k(), Kind::Name { var: Some(_), .. })
                && matches!(
                    &*key.k(),
                    Kind::Name { .. } | Kind::Number(_) | Kind::Str(_) | Kind::BinOp { .. }
                )
        }
        _ => false,
    };
    out
}

enum KeyOffset {
    Invalid,
    Lit(Num),
    Var(Var, Num),
}

fn key_offset(k: &Node) -> KeyOffset {
    let k = strip_paren(k);
    let out = match &*k.k() {
        Kind::Number(n) => KeyOffset::Lit(n.to_num()),
        Kind::Name { var: Some(v), .. } => {
            KeyOffset::Var(v.clone(), Num::Int(Int128::from_i128(0)))
        }
        Kind::BinOp { op, left, right } if *op == "+" || *op == "-" => {
            if let Kind::Name { var: Some(v), .. } = &*left.k() {
                if let Kind::Number(n) = &*right.k() {
                    return KeyOffset::Var(
                        v.clone(),
                        if *op == "+" {
                            n.to_num()
                        } else {
                            n.to_num().negate()
                        },
                    );
                }
            }
            KeyOffset::Invalid
        }
        _ => KeyOffset::Invalid,
    };
    out
}

fn distinct_targets(a: &Node, b: &Node) -> bool {
    if matches!(&*a.k(), Kind::Name { .. }) && matches!(&*b.k(), Kind::Name { .. }) {
        let va = match &*a.k() {
            Kind::Name { var, .. } => var.clone(),
            _ => unreachable!(),
        };
        let vb = match &*b.k() {
            Kind::Name { var, .. } => var.clone(),
            _ => unreachable!(),
        };
        return match (va, vb) {
            (Some(va), Some(vb)) => !Rc::ptr_eq(&va, &vb),
            _ => false,
        };
    }
    let (aobj, akey) = match as_index(a) {
        Some(x) => x,
        None => return false,
    };
    let (bobj, bkey) = match as_index(b) {
        Some(x) => x,
        None => return false,
    };
    let va = match &*aobj.k() {
        Kind::Name { var: Some(v), .. } => v.clone(),
        _ => return false,
    };
    let vb = match &*bobj.k() {
        Kind::Name { var: Some(v), .. } => v.clone(),
        _ => return false,
    };
    if !Rc::ptr_eq(&va, &vb) {
        return false;
    }
    if let (Kind::Str(sa), Kind::Str(sb)) = (&*akey.k(), &*bkey.k()) {
        return sa != sb;
    }
    match (key_offset(&akey), key_offset(&bkey)) {
        (KeyOffset::Invalid, _) | (_, KeyOffset::Invalid) => false,
        (KeyOffset::Lit(x), KeyOffset::Lit(y)) => !num_eq(&x, &y),
        (KeyOffset::Var(va, oa), KeyOffset::Var(vb, ob)) => {
            Rc::ptr_eq(&va, &vb) && !num_eq(&oa, &ob)
        }
        _ => false,
    }
}

fn fresh_table_var_id(id: usize, info: &Info) -> bool {
    if info.assigns.get(&id).copied().unwrap_or(0) != 0 {
        return false;
    }
    match info.inits.get(&id) {
        Some(n) => matches!(&*n.k(), Kind::Table(_)),
        None => false,
    }
}

fn fresh_table_var(v: Option<&Var>, info: &Info) -> bool {
    match v {
        Some(v) => fresh_table_var_id(vid(v), info),
        None => false,
    }
}

fn distinct_locations(a: &Node, b: &Node, info: &Info) -> bool {
    if distinct_targets(a, b) {
        return true;
    }
    let (aobj, _) = match as_index(a) {
        Some(x) => x,
        None => return false,
    };
    let (bobj, _) = match as_index(b) {
        Some(x) => x,
        None => return false,
    };
    let va = match &*aobj.k() {
        Kind::Name { var, .. } => var.clone(),
        _ => return false,
    };
    let vb = match &*bobj.k() {
        Kind::Name { var, .. } => var.clone(),
        _ => return false,
    };
    let neq = match (&va, &vb) {
        (Some(x), Some(y)) => !Rc::ptr_eq(x, y),
        (None, None) => false,
        _ => true,
    };
    neq && fresh_table_var(va.as_ref(), info) && fresh_table_var(vb.as_ref(), info)
}

fn pure_value(e: &Node) -> bool {
    let e = strip_paren(e);
    if is_literal(&e) {
        return true;
    }
    let out = match &*e.k() {
        Kind::Table(fields) => fields.iter().all(|Field(kind, k, v)| {
            (*kind != FieldKind::Expr || expr_key_literal(k)) && pure_value(v)
        }),
        _ => read_expr(&e),
    };
    out
}

fn plain_tables(body: &[Node], info: &Info) -> HashSet<usize> {
    let mut ok: HashSet<u64> = HashSet::new();
    for n in walk_block(body) {
        match &*n.k() {
            Kind::Index { obj, .. } => {
                if matches!(&*obj.k(), Kind::Name { .. }) {
                    ok.insert(obj.id);
                }
            }
            Kind::UnOp { op, operand } if *op == "#" => {
                if matches!(&*operand.k(), Kind::Name { .. }) {
                    ok.insert(operand.id);
                }
            }
            Kind::Return { exprs } => {
                for e in exprs {
                    if matches!(&*e.k(), Kind::Name { .. }) {
                        ok.insert(e.id);
                    }
                }
            }
            _ => {}
        }
    }
    let mut plain: HashSet<usize> = info
        .inits
        .keys()
        .copied()
        .filter(|&id| fresh_table_var_id(id, info))
        .collect();
    for n in walk_block(body) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if plain.contains(&vid(v)) && !ok.contains(&n.id) {
                plain.remove(&vid(v));
            }
        }
    }
    plain
}

fn unobservable(
    e: &Node,
    plain: &HashSet<usize>,
    info: &Info,
    inits: &HashMap<usize, Node>,
) -> bool {
    let e = strip_paren(e);
    if is_literal(&e) {
        return true;
    }
    let out = match &*e.k() {
        Kind::Name { var, .. } => var.is_some(),
        Kind::Table(fields) => fields.iter().all(|Field(kind, k, v)| {
            (*kind != FieldKind::Expr || expr_key_literal(k)) && unobservable(v, plain, info, inits)
        }),
        Kind::BinOp { .. } | Kind::UnOp { .. } => stable_numeric(&e, info, inits),
        Kind::Index { obj, key } => {
            matches!(&*obj.k(), Kind::Name { var: Some(v), .. } if plain.contains(&vid(v)))
                && unobservable(key, plain, info, inits)
        }
        _ => false,
    };
    out
}

struct MultiPlan {
    values: Vec<Node>,
    group_exprs: Vec<Node>,
    temp_ids: HashSet<usize>,
    temp_vals: Vec<Node>,
    first: Node,
    first_is_temp: bool,
    end: usize,
    new_node: Node,
}

fn multi_assign_plan(lst: &[Node], i: usize, info: &Info) -> Option<MultiPlan> {
    let mut k = i;
    let mut temps: HashMap<usize, Node> = HashMap::new();
    while k < lst.len() {
        let ld = match local_data(&lst[k]) {
            Some(x) => x,
            None => break,
        };
        let vs = match &ld.vars {
            Some(v) if v.len() == 1 => v,
            _ => break,
        };
        if ld.exprs.len() != 1 || any_attr(&ld.attribs) {
            break;
        }
        let v = vs[0].clone();
        if info.refs.get(&vid(&v)).copied().unwrap_or(0) != 1
            || info.assigns.get(&vid(&v)).copied().unwrap_or(0) != 0
            || !pure_value(&ld.exprs[0])
        {
            break;
        }
        temps.insert(vid(&v), ld.exprs[0].clone());
        k += 1;
    }
    let mut m = k;
    while m < lst.len() {
        match &*lst[m].k() {
            Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => m += 1,
            _ => break,
        }
    }
    let assigns: Vec<Node> = lst[k..m].to_vec();
    if temps.is_empty() || assigns.len() < 2 {
        return None;
    }
    let mut used: Vec<usize> = Vec::new();
    for (j, a) in assigns.iter().enumerate() {
        if let Some((_, exprs)) = assign_parts(a) {
            if let Kind::Name { var: Some(v), .. } = &*exprs[0].k() {
                if temps.contains_key(&vid(v)) {
                    used.push(j);
                }
            }
        }
    }
    if used.len() != temps.len() {
        return None;
    }
    let mut uvars: HashSet<Option<usize>> = HashSet::new();
    for &j in &used {
        if let Some((_, exprs)) = assign_parts(&assigns[j]) {
            if let Kind::Name { var, .. } = &*exprs[0].k() {
                uvars.insert(var.as_ref().map(vid));
            }
        }
    }
    if uvars.len() != temps.len() {
        return None;
    }
    let n = *used.last().unwrap() + 1;
    let group: Vec<Node> = assigns[..n].to_vec();
    let mut targets: Vec<Node> = Vec::new();
    let mut group_exprs: Vec<Node> = Vec::new();
    for a in &group {
        let (t, e) = assign_parts(a)?;
        targets.push(t[0].clone());
        group_exprs.push(e[0].clone());
    }
    let mut ok = group_exprs.iter().all(|x| {
        pure_value(x)
            || matches!(&*x.k(), Kind::Name { var: Some(v), .. } if temps.contains_key(&vid(v)))
    });
    let tvars: HashSet<usize> = temps.keys().copied().collect();
    let mut values: Vec<Node> = Vec::new();
    for (j, x) in group_exprs.iter().enumerate() {
        if targets.iter().any(|t| {
            walk(t).iter().any(
                |nd| matches!(&*nd.k(), Kind::Name { var: Some(v), .. } if tvars.contains(&vid(v))),
            )
        }) {
            ok = false;
        }
        if let Kind::Name { var: Some(v), .. } = &*x.k() {
            if let Some(orig) = temps.get(&vid(v)) {
                values.push(orig.clone());
                continue;
            }
        }
        if j > 0 {
            let mut written: HashSet<Option<usize>> = HashSet::new();
            for t in &targets[..j] {
                let w = match &*t.k() {
                    Kind::Name { var, .. } => var.as_ref().map(vid),
                    Kind::Index { obj, .. } => match &*obj.k() {
                        Kind::Name { var, .. } => var.as_ref().map(vid),
                        _ => None,
                    },
                    _ => None,
                };
                written.insert(w);
            }
            if written.contains(&None) {
                ok = false;
            } else if walk(x).iter().any(
                |nd| matches!(&*nd.k(), Kind::Name { var: Some(v), .. } if written.contains(&Some(vid(v)))),
            ) {
                ok = false;
            }
        }
        values.push(x.clone());
    }
    if ok {
        for p in 0..targets.len() {
            for q in p + 1..targets.len() {
                if !distinct_locations(&targets[p], &targets[q], info) {
                    ok = false;
                }
            }
        }
    }
    if !ok {
        return None;
    }
    let mut temp_vals: Vec<Node> = Vec::new();
    for q in i..k {
        if let Some(ld) = local_data(&lst[q]) {
            if let Some(vs) = &ld.vars {
                if let Some(e) = temps.get(&vid(&vs[0])) {
                    temp_vals.push(e.clone());
                }
            }
        }
    }
    let first = group_exprs[0].clone();
    let first_is_temp = match &*first.k() {
        Kind::Name { var: Some(v), .. } => temps.contains_key(&vid(v)),
        _ => false,
    };
    let new_node = Assign(targets.clone(), values.clone());
    Some(MultiPlan {
        values,
        group_exprs,
        temp_ids: tvars,
        temp_vals,
        first,
        first_is_temp,
        end: k + n,
        new_node,
    })
}

fn multi_plan_observable_ok(
    plan: &MultiPlan,
    plain: &HashSet<usize>,
    inits: &HashMap<usize, Node>,
    info: &Info,
) -> bool {
    let obs = |e: &Node| !unobservable(e, plain, info, inits);
    let mut before: Vec<Node> = plan.temp_vals.iter().filter(|e| obs(e)).cloned().collect();
    if !plan.first_is_temp && obs(&plan.first) {
        before.push(plan.first.clone());
    }
    let values_obs: Vec<u64> = plan
        .values
        .iter()
        .filter(|e| obs(e))
        .map(|e| e.id)
        .collect();
    let before_ids: Vec<u64> = before.iter().map(|e| e.id).collect();
    if values_obs != before_ids {
        return false;
    }
    for (j, x) in plan.group_exprs.iter().enumerate() {
        if j > 0 {
            let is_temp = match &*x.k() {
                Kind::Name { var: Some(v), .. } => plan.temp_ids.contains(&vid(v)),
                _ => false,
            };
            if !is_temp && obs(x) {
                return false;
            }
        }
    }
    true
}

// prostone @ leakd.fr

pub fn recover_multi_assign(body: &mut Vec<Node>) -> bool {
    let mut info = Info::new(body);
    let mut changed = false;
    for lr in all_list_refs(body) {
        let mut i = 0usize;
        loop {
            if i >= list_len(body, &lr) {
                break;
            }
            let plan = with_list(body, &lr, &mut |lst| multi_assign_plan(lst, i, &info)).flatten();
            if let Some(plan) = plan {
                let plain = plain_tables(body, &info);
                let inits = numeric_inits(body);
                if multi_plan_observable_ok(&plan, &plain, &inits, &info) {
                    let end = plan.end;
                    with_list(body, &lr, &mut |lst| {
                        if end <= lst.len() {
                            replace_range(lst, i, end, vec![plan.new_node.clone()]);
                        }
                    });
                    changed = true;
                    info = Info::new(body);
                }
            }
            i += 1;
        }
    }
    changed
}

fn lib_call(e: &Node, lib: &str, fname: &str, info: &Info) -> bool {
    let func = match &*e.k() {
        Kind::Call { func, .. } => func.clone(),
        _ => return false,
    };
    if let Some((obj, key)) = as_index(&func) {
        if let Kind::Name { name, var: None } = &*obj.k() {
            if &**name == lib && as_str(&key).as_deref() == Some(fname) {
                return info.global_stable(lib);
            }
        }
    }
    false
}

pub fn fold_pack_move(body: &mut Vec<Node>) -> bool {
    let mut info = Info::new(body);
    let mut changed = false;
    for lr in all_list_refs(body) {
        let mut i = 1usize;
        loop {
            if i + 1 >= list_len(body, &lr) {
                break;
            }
            let mut matched = false;
            with_list(body, &lr, &mut |lst| {
                let d = lst[i - 1].clone();
                let s1 = lst[i].clone();
                let s2 = lst[i + 1].clone();
                let ld = match local_data(&d) {
                    Some(x) => x,
                    None => return,
                };
                let l1 = match local_data(&s1) {
                    Some(x) => x,
                    None => return,
                };
                let dvars = match &ld.vars {
                    Some(v) if v.len() == 1 => v,
                    _ => return,
                };
                let s1vars = match &l1.vars {
                    Some(v) if v.len() == 1 => v,
                    _ => return,
                };
                if ld.exprs.len() != 1 || l1.exprs.len() != 1 {
                    return;
                }
                if table_fields(&ld.exprs[0]).is_none() {
                    return;
                }
                let (_, pack_args) = match as_call(&l1.exprs[0]) {
                    Some(x) => x,
                    None => return,
                };
                if pack_args.len() != 1 || !lib_call(&l1.exprs[0], "table", "pack", &info) {
                    return;
                }
                let call = match &*s2.k() {
                    Kind::CallStat { call } => call.clone(),
                    _ => return,
                };
                let (_, m_args) = match as_call(&call) {
                    Some(x) => x,
                    None => return,
                };
                if m_args.len() != 5 || !lib_call(&call, "table", "move", &info) {
                    return;
                }
                let tbl = dvars[0].clone();
                let pv = s1vars[0].clone();
                let a = &m_args;
                let a0_ok = is_name(&a[0], &pv);
                let a1_ok = as_number(&a[1])
                    .map(|n| num_eq(&n, &Num::Int(Int128::from_i128(1))))
                    .unwrap_or(false);
                let a2_ok = match as_index(&a[2]) {
                    Some((obj, key)) => is_name(&obj, &pv) && as_str(&key).as_deref() == Some("n"),
                    None => false,
                };
                let fields = match table_fields(&ld.exprs[0]) {
                    Some(f) => f,
                    None => return,
                };
                let pos_idx: Vec<usize> = fields
                    .iter()
                    .enumerate()
                    .filter(|(_, f)| f.0 == FieldKind::Pos)
                    .map(|(idx, _)| idx)
                    .collect();
                let a3_ok = as_number(&a[3])
                    .map(|n| num_eq(&n, &Num::Int(Int128::from_i128(pos_idx.len() as i128 + 1))))
                    .unwrap_or(false);
                let a4_ok = is_name(&a[4], &tbl);
                let refs_ok = info.refs.get(&vid(&pv)).copied().unwrap_or(0) == 2;
                if !(a0_ok && a1_ok && a2_ok && a3_ok && a4_ok && refs_ok) {
                    return;
                }
                let table_node = ld.exprs[0].clone();
                let mut fields = match table_fields(&table_node) {
                    Some(f) => f,
                    None => return,
                };
                if let Some(&li) = pos_idx.last() {
                    let paren_inner = match &*fields[li].2.k() {
                        Kind::Paren { expr } => Some(expr.clone()),
                        _ => None,
                    };
                    if let Some(inner) = paren_inner {
                        let val = fields[li].2.clone();
                        let j = fields
                            .iter()
                            .position(|f| {
                                f.0 == FieldKind::Pos && f.1.is_none() && Rc::ptr_eq(&f.2, &val)
                            })
                            .unwrap_or(li);
                        fields[j] = Field(FieldKind::Pos, None, inner);
                    }
                }
                fields.push(Field(FieldKind::Pos, None, pack_args[0].clone()));
                if let Kind::Table(fm) = &mut *table_node.km() {
                    *fm = fields;
                }
                lst.remove(i + 1);
                lst.remove(i);
                matched = true;
            });
            if matched {
                changed = true;
                info = Info::new(body);
            } else {
                i += 1;
            }
        }
    }
    changed
}

pub fn coalesce_param_copies(body: &mut Vec<Node>) -> bool {
    let mut info = Info::new(body);
    let mut changed = false;
    let funcs: Vec<Node> = walk_block(body)
        .into_iter()
        .filter(|n| matches!(&*n.k(), Kind::Function(_)))
        .collect();
    for fn_node in funcs {
        let (params, stats) = match &*fn_node.k() {
            Kind::Function(fd) => (fd.pvars.clone().unwrap_or_default(), fd.body.clone()),
            _ => continue,
        };
        let params: HashSet<usize> = params.iter().map(vid).collect();
        for s in stats {
            let ld = match local_data(&s) {
                Some(x) => x,
                None => continue,
            };
            let vars = match &ld.vars {
                Some(v) if v.len() == 1 => v,
                _ => continue,
            };
            if ld.exprs.len() != 1 || any_attr(&ld.attribs) {
                continue;
            }
            let y = match &*ld.exprs[0].k() {
                Kind::Name { var: Some(v), .. } if params.contains(&vid(v)) => v.clone(),
                _ => continue,
            };
            if info.refs.get(&vid(&y)).copied().unwrap_or(0) != 1 {
                continue;
            }
            let x = vars[0].clone();
            let bstats = match &*fn_node.k() {
                Kind::Function(fd) => fd.body.clone(),
                _ => continue,
            };
            for nd in walk_block(&bstats) {
                if is_name(&nd, &x) {
                    let yname = var_name(&y);
                    if let Kind::Name { name, var } = &mut *nd.km() {
                        *name = yname.into();
                        *var = Some(y.clone());
                    }
                }
            }
            if let Kind::Function(fd) = &mut *fn_node.km() {
                if let Some(pos) = fd.body.iter().position(|n| Rc::ptr_eq(n, &s)) {
                    fd.body.remove(pos);
                }
            }
            info = Info::new(body);
            changed = true;
        }
    }
    changed
}

fn bare_decl(s: &Node) -> bool {
    match &*s.k() {
        Kind::Local(l) => vars_nonempty(&l.vars) && l.exprs.is_empty() && !any_attr(&l.attribs),
        _ => false,
    }
}

pub fn fold_for_header(body: &mut Vec<Node>) -> bool {
    let mut changed = false;
    let info = Info::new(body);
    for lr in all_list_refs(body) {
        let mut j = 1usize;
        loop {
            if j >= list_len(body, &lr) {
                break;
            }
            let mut acted = false;
            with_list(body, &lr, &mut |lst| {
                let g = lst[j].clone();
                let d = lst[j - 1].clone();
                let gen_exprs: Option<Vec<Node>> = match &*g.k() {
                    Kind::GenFor(st) => Some(st.exprs.clone()),
                    _ => None,
                };
                if let Some(exprs) = &gen_exprs {
                    if exprs.len() == 3 && bare_decl(&d) {
                        let mut k = j - 1;
                        while k > 0 && bare_decl(&lst[k]) {
                            k -= 1;
                        }
                        let it = lst[k].clone();
                        if let Some(ld) = local_data(&it) {
                            let ok = ld.vars.as_ref().map(|v| v.len() == 3).unwrap_or(false)
                                && ld.exprs.len() == 1
                                && exprs
                                    .iter()
                                    .zip(ld.vars.as_ref().unwrap().iter())
                                    .all(|(e, v)| is_name(e, v));
                            if ok {
                                lst.remove(k);
                                lst.insert(j - 1, it);
                                acted = true;
                                return;
                            }
                        }
                    }
                }
                if let Some(exprs) = &gen_exprs {
                    if exprs.len() == 3 {
                        if let Some(ld) = local_data(&d) {
                            let ok = ld.vars.as_ref().map(|v| v.len() == 3).unwrap_or(false)
                                && ld.exprs.len() == 1
                                && !any_attr(&ld.attribs);
                            if ok {
                                let vs = ld.vars.as_ref().unwrap();
                                let names_ok =
                                    exprs.iter().zip(vs.iter()).all(|(e, v)| is_name(e, v));
                                let refs_ok = vs
                                    .iter()
                                    .all(|v| info.refs.get(&vid(v)).copied().unwrap_or(0) == 1);
                                if names_ok && refs_ok {
                                    if let Kind::GenFor(gm) = &mut *g.km() {
                                        gm.exprs = vec![ld.exprs[0].clone()];
                                    }
                                    lst.remove(j - 1);
                                    acted = true;
                                    return;
                                }
                            }
                        }
                    }
                }
            });
            if acted {
                changed = true;
            } else {
                j += 1;
            }
        }
    }
    changed
}

pub fn orient_conditions(body: &mut [Node]) {
    for node in walk_block(body) {
        let new_cond: Option<Node> = match &*node.k() {
            Kind::If(st) => {
                let has_else = st.orelse.as_ref().map(|o| !o.is_empty()).unwrap_or(false);
                if st.tests.len() != 1 || !has_else {
                    None
                } else if let Kind::UnOp { op, operand } = &*st.tests[0].k() {
                    if *op == "not" {
                        let mut c = operand.clone();
                        loop {
                            let next = match &*c.k() {
                                Kind::Paren { expr } => Some(expr.clone()),
                                _ => None,
                            };
                            match next {
                                Some(n) => c = n,
                                None => break,
                            }
                        }
                        Some(c)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(c) = new_cond {
            if let Kind::If(st) = &mut *node.km() {
                st.tests[0] = c;
                let b0 = st.blocks[0].clone();
                let old = st.orelse.take().unwrap();
                st.blocks[0] = old;
                st.orelse = Some(b0);
            }
        }
    }
}

pub fn polish(mut body: Vec<Node>) -> Vec<Node> {
    for _ in 0..4 {
        let a = inline_aliases(&mut body);
        let b = remove_pure_calls(&mut body);
        let c = flatten_else(&mut body);
        let d = recover_generic_for(&mut body);
        let e = recover_numeric_for(&mut body);
        let f = fold_for_header(&mut body);
        let g = simplify_conditions(&mut body);
        let h = strip_for_tonumber(&mut body);
        let mut k = prune_unread(&mut body);
        k = fold_string_char(&mut body) || k;
        k = inline_numeric_temps(&mut body) || k;
        k = recover_multi_assign(&mut body) || k;
        k = coalesce_param_copies(&mut body) || k;
        k = fold_pack_move(&mut body) || k;
        if !(a || b || c || d || e || f || g || h || k) {
            break;
        }
    }
    strip_trailing_returns(&mut body);
    orient_conditions(&mut body);
    body
}

// By LeakD - leakd.fr
