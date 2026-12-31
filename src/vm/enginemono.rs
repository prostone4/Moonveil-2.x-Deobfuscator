// prostone - leakd.fr

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::cfg::{block as new_block, Block, Term, CFG};
use crate::ir::var::{v, var_id, var_name, FrameRef, Var};
use crate::loading::loader::Sample;
use crate::syntax::ast::*;
use crate::vm::engine::*;
use crate::vm::enginelift::{fresh_copy_list, multi_key, same_hint, state_key, MultiKey, StateKey};
use crate::vm::enginelift2::CapturedState;
use crate::vm::luaeval::{const_eval, truthy};
use crate::vm::value::*;

pub const UNIT_STEPS: usize = 3_000_000;
pub const KEY_PROBE_IR: usize = 300;
pub const TYPE_CANDIDATES: [&str; 4] = ["number", "function", "string", "table"];
const IRREGULAR_CALLS: [&str; 8] = [
    "tonumber",
    "tostring",
    "getmetatable",
    "pairs",
    "next",
    "rawlen",
    "rawget",
    "error",
];
const HASHING_CALLS: [&str; 8] = [
    "byte", "char", "band", "bxor", "rshift", "lshift", "rrotate", "lrotate",
];

fn find_loop_elem_elements(elements: &[Node]) -> Option<i64> {
    let mut best: Option<(usize, i64)> = None;
    for (i, e) in elements.iter().enumerate() {
        let fk = match crate::vm::vmdump::factory_kind(e) {
            Some(fk) => fk,
            None => continue,
        };
        if fk < 2 {
            continue;
        }
        let n = expr_to_source(e).chars().count();
        if best.map(|(bn, _)| n > bn).unwrap_or(true) {
            best = Some((n, i as i64 + 1));
        }
    }
    best.map(|(_, i)| i)
}

pub fn find_loop_elem(sample: &Sample) -> Res<i64> {
    find_loop_elem_elements(&sample.elements).ok_or_else(|| {
        MvError::Lift("find_loop_elem: no closure factory with at least two parameters".into())
    })
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum MonoValKey {
    State(StateKey),
    Multi(String, i64),
    Obj(u64),
}

fn mono_value_key(v: Option<&Value>) -> MonoValKey {
    match v {
        None => MonoValKey::State(StateKey::Const(PyKey::Nil)),
        Some(Value::Nil) | Some(Value::Bool(_)) | Some(Value::Num(_)) | Some(Value::Str(_))
        | Some(Value::Lin(_)) | Some(Value::Sym(_)) => MonoValKey::State(state_key(v.unwrap())),
        Some(Value::SymMulti(m)) => MonoValKey::Multi(var_name(&m.var), m.offset),
        Some(other) => MonoValKey::Obj(oid(other)),
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub enum MonoNodeKey {
    End,
    Pc(i64, Vec<(String, MonoValKey)>, MultiKey),
}

pub type MonoStateMap = HashMap<u64, Value>;

#[derive(Clone)]
pub struct MonoUnitArgs {
    pub pc: Option<i64>,
    pub state: Option<MonoStateMap>,
    pub multi: Option<(i64, Rc<SymMulti>)>,
}

#[derive(Clone)]
pub enum BinOpKind {
    Add,
    Sub,
    Mul,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Other(String),
}

#[derive(Clone)]
pub enum UnOpKind {
    Not,
    Other(String),
}

#[derive(Clone)]
pub enum TargetOp {
    Global(String),
    Local(Var),
    Index(ExprOp, ExprOp),
}

#[derive(Clone)]
pub enum CompoundTarget {
    Name { read: ExprOp, assign: TargetOp },
    Index { obj: ExprOp, key: ExprOp },
}

#[derive(Clone)]
pub enum MultiOp {
    Vararg,
    Call(Box<CallOp>),
}

#[derive(Clone)]
pub struct ExprListOp {
    pub items: Vec<ExprOp>,
    pub tail: Option<MultiOp>,
    pub want: Option<usize>,
}

#[derive(Clone)]
pub enum CallOp {
    Call {
        func: ExprOp,
        args: ExprListOp,
    },
    Method {
        obj: ExprOp,
        name: String,
        key: PyKey,
        args: ExprListOp,
    },
}

#[derive(Clone)]
pub enum FieldOp {
    Pos(ExprOp),
    PosMulti(MultiOp),
    Named(PyKey, ExprOp),
    Expr(Option<ExprOp>, ExprOp),
}

#[derive(Clone)]
pub enum ExprOp {
    Const(Value),
    Local {
        var: Var,
        name: String,
    },
    Global {
        name: String,
        key: PyKey,
    },
    IndexConst {
        obj: Box<ExprOp>,
        key: Value,
        key_pk: PyKey,
    },
    Index {
        obj: Box<ExprOp>,
        key: Box<ExprOp>,
    },
    Call(Box<CallOp>),
    BinOp {
        op: BinOpKind,
        left: Box<ExprOp>,
        right: Box<ExprOp>,
    },
    And(Box<ExprOp>, Box<ExprOp>),
    Or(Box<ExprOp>, Box<ExprOp>),
    UnOp {
        op: UnOpKind,
        operand: Box<ExprOp>,
    },
    Vararg,
    Closure(Node),
    Table(Vec<FieldOp>),
    IfExpr {
        conds: Vec<ExprOp>,
        values: Vec<ExprOp>,
        orelse: Box<ExprOp>,
    },
    Raw(Node),
}

#[derive(Clone)]
pub enum StmtOp {
    Assign {
        targets: Vec<TargetOp>,
        exprs: ExprListOp,
    },
    AssignLocal {
        var: Var,
        expr: ExprOp,
    },
    AssignGlobal {
        name: String,
        expr: ExprOp,
    },
    Local {
        vars: Vec<Var>,
        exprs: Option<ExprListOp>,
    },
    CallStat(CallOp),
    Compound {
        target: CompoundTarget,
        op: String,
        expr: ExprOp,
    },
    If {
        tests: Vec<ExprOp>,
        blocks: Vec<Vec<StmtOp>>,
        orelse: Option<Vec<StmtOp>>,
    },
    While {
        cond: ExprOp,
        body: Vec<StmtOp>,
    },
    Repeat {
        body: Vec<StmtOp>,
        cond: ExprOp,
    },
    NumFor {
        var: Option<Var>,
        start: ExprOp,
        stop: ExprOp,
        step: Option<ExprOp>,
        body: Vec<StmtOp>,
    },
    GenFor {
        vars: Vec<Var>,
        exprs: ExprListOp,
        body: Vec<StmtOp>,
    },
    Do(Vec<StmtOp>),
    Return(ExprListOp),
    BreakOp,
    ContinueOp,
    LocalFunction {
        var: Option<Var>,
        func: Node,
    },
    FunctionStat {
        target: TargetOp,
        func: Node,
    },
    Comment,
    Raw(Node),
}

pub enum TermOp {
    Jump(usize),
    Cond(ExprOp, usize, usize),
    Ret(ExprListOp),
    Exit,
    Invalid(u64),
}

pub struct CompiledBlock {
    pub body: Vec<StmtOp>,
    pub term: TermOp,
}

pub struct CompiledCfg {
    pub blocks: Vec<CompiledBlock>,
    pub entry: usize,
}

#[derive(Clone)]
enum CompiledFunc {
    Cfg(Rc<CompiledCfg>),
    Body(Rc<Vec<StmtOp>>),
}

thread_local! {
    static COMPILED_FUNCS: RefCell<HashMap<(u64, bool), CompiledFunc>> = RefCell::new(HashMap::new());
}

pub fn clear_compiled() {
    COMPILED_FUNCS.with(|c| c.borrow_mut().clear());
}

#[derive(Clone)]
pub struct Summary {
    ub: HashSet<u64>,
    db: HashSet<u64>,
    ops: Vec<(Var, Option<PyKey>)>,
    cv: HashSet<u64>,
}

pub struct RunLoop {
    pub inner: Node,
    pub factory: Node,
    pub cfg: CFG,
    pub blocks: Vec<Block>,
    pub fetch: Block,
    pub pcvar: Var,
    pub codevar: Var,
    pub instvar: Var,
    pub fetches: HashSet<u64>,
    pub regs_index: usize,
    pub params: Vec<Var>,
    pub allvars: Vec<Var>,
    pub state_vars: Vec<Var>,
    pub live: HashMap<u64, HashSet<u64>>,
    pub use_: HashMap<u64, HashSet<u64>>,
    pub defs: HashMap<u64, HashSet<u64>>,
    pub live_unit: HashMap<u64, HashSet<u64>>,
    pub vars: HashMap<u64, Var>,
    pub summaries: RefCell<HashMap<u64, Summary>>,
    pub relevant: RefCell<HashMap<(u64, Vec<(String, String)>), Vec<Var>>>,
    pub index: HashMap<u64, usize>,
    pub fetch_idx: usize,
    pub entry_idx: usize,
    pub program: Vec<CompiledBlock>,
    pub is_fetch: Vec<bool>,
}

fn mono_vars_in(e: &Node, out: &mut HashSet<u64>, byid: &mut HashMap<u64, Var>) {
    for n in walk(e) {
        if let Kind::Name { var: Some(vv), .. } = &*n.k() {
            let id = var_id(vv);
            out.insert(id);
            byid.entry(id).or_insert_with(|| vv.clone());
        }
    }
}

fn mono_stat_uses_defs(s: &Node, byid: &mut HashMap<u64, Var>) -> (HashSet<u64>, HashSet<u64>) {
    let mut uses: HashSet<u64> = HashSet::new();
    let mut defs: HashSet<u64> = HashSet::new();
    let k = s.k();
    match &*k {
        Kind::Assign { targets, exprs } => {
            for tg in targets.iter() {
                if let Kind::Name { var, .. } = &*tg.k() {
                    if let Some(vv) = var {
                        defs.insert(var_id(vv));
                        byid.entry(var_id(vv)).or_insert_with(|| vv.clone());
                    }
                } else {
                    mono_vars_in(tg, &mut uses, byid);
                }
            }
            for e in exprs.iter() {
                mono_vars_in(e, &mut uses, byid);
            }
        }
        Kind::Local(l) => {
            for e in &l.exprs {
                mono_vars_in(e, &mut uses, byid);
            }
            if let Some(vars) = &l.vars {
                for vv in vars {
                    defs.insert(var_id(vv));
                    byid.entry(var_id(vv)).or_insert_with(|| vv.clone());
                }
            }
        }
        _ => {
            for c in k.children() {
                mono_vars_in(&c, &mut uses, byid);
            }
        }
    }
    (uses, defs)
}

fn mono_same_fetch(st: &Node, inst: &Var, code: &Var, pc: &Var) -> bool {
    let pair: Option<(Node, Node)> = {
        let kk = st.k();
        match &*kk {
            Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                Some((targets[0].clone(), exprs[0].clone()))
            }
            _ => None,
        }
    };
    let (tg, ex) = match pair {
        Some(p) => p,
        None => return false,
    };
    let tv = {
        let k = tg.k();
        matches!(&*k, Kind::Name { var: Some(vv), .. } if var_id(vv) == var_id(inst))
    };
    if !tv {
        return false;
    }
    let k = ex.k();
    match &*k {
        Kind::Index { obj, key } => {
            let ov =
                matches!(&*obj.k(), Kind::Name { var: Some(vv), .. } if var_id(vv) == var_id(code));
            let kv =
                matches!(&*key.k(), Kind::Name { var: Some(vv), .. } if var_id(vv) == var_id(pc));
            ov && kv
        }
        _ => false,
    }
}

// Made by prostone - leakd.fr

fn mono_in_cycle(b: &Block) -> bool {
    let mut seen: HashSet<u64> = HashSet::new();
    let mut stack: Vec<Block> = b.borrow().succs();
    while let Some(x) = stack.pop() {
        if Rc::ptr_eq(&x, b) {
            return true;
        }
        if !seen.insert(x.borrow().id) {
            continue;
        }
        stack.extend(x.borrow().succs());
    }
    false
}

fn mono_find_fetch(
    cfg: &CFG,
    blocks_in: Vec<Block>,
) -> Res<(Vec<Block>, Block, Var, Var, Var, HashSet<u64>)> {
    let mut blocks = blocks_in;
    let mut cands: Vec<(Block, usize, Var, Var, Var)> = Vec::new();
    for b in &blocks {
        let stats = b.borrow().stats.clone();
        for (i, st) in stats.iter().enumerate() {
            let pair: Option<(Node, Node)> = {
                let kk = st.k();
                match &*kk {
                    Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                        Some((targets[0].clone(), exprs[0].clone()))
                    }
                    _ => None,
                }
            };
            let (tg, ex) = match pair {
                Some(p) => p,
                None => continue,
            };
            let inst = match &*tg.k() {
                Kind::Name { var: Some(vv), .. } => vv.clone(),
                _ => continue,
            };
            let (obj, key) = match &*ex.k() {
                Kind::Index { obj, key } => (obj.clone(), key.clone()),
                _ => continue,
            };
            let code = match &*obj.k() {
                Kind::Name { var: Some(vv), .. } => vv.clone(),
                _ => continue,
            };
            let pc = match &*key.k() {
                Kind::Name { var: Some(vv), .. } => vv.clone(),
                _ => continue,
            };
            let mut reads = 0usize;
            for st2 in &stats[i + 1..] {
                for n in walk(st2) {
                    if let Kind::Index { obj, key } = &*n.k() {
                        if let Kind::Name { var: Some(ov), .. } = &*obj.k() {
                            if var_id(ov) == var_id(&inst) && matches!(&*key.k(), Kind::Number(_)) {
                                reads += 1;
                            }
                        }
                    }
                }
            }
            if reads > 0 && mono_in_cycle(b) {
                cands.push((b.clone(), i, inst.clone(), code, pc));
            }
        }
    }
    if cands.is_empty() {
        return Err(MvError::Lift(
            "cannot find the instruction fetch of the run loop".into(),
        ));
    }
    let order: HashMap<u64, usize> = blocks
        .iter()
        .enumerate()
        .map(|(k, b)| (b.borrow().id, k))
        .collect();
    cands.sort_by_key(|c| order.get(&c.0.borrow().id).copied().unwrap_or(usize::MAX));
    let (b0, i, inst, code, pc) = cands.remove(0);
    let mut cfg2 = cfg.clone();
    let mut b = b0;
    if i != 0 {
        let stats = b.borrow().stats.clone();
        let nb = new_block(stats[i..].to_vec());
        nb.borrow_mut().term = b.borrow().term.clone();
        {
            let mut bd = b.borrow_mut();
            bd.stats = stats[..i].to_vec();
            bd.term = Some(Term::Jump(nb.clone()));
        }
        blocks = cfg2.compute_preds();
        b = nb;
    }
    let mut fetches: HashSet<u64> = HashSet::new();
    fetches.insert(b.borrow().id);
    for x0 in blocks.clone() {
        if Rc::ptr_eq(&x0, &b) {
            continue;
        }
        let stats = x0.borrow().stats.clone();
        let k = stats
            .iter()
            .position(|st| mono_same_fetch(st, &inst, &code, &pc));
        let k = match k {
            Some(k) => k,
            None => continue,
        };
        let mut x = x0;
        if k != 0 {
            let nb = new_block(stats[k..].to_vec());
            nb.borrow_mut().term = x.borrow().term.clone();
            {
                let mut xd = x.borrow_mut();
                xd.stats = stats[..k].to_vec();
                xd.term = Some(Term::Jump(nb.clone()));
            }
            x = nb;
        }
        fetches.insert(x.borrow().id);
    }
    blocks = cfg2.compute_preds();
    Ok((blocks, b, pc, code, inst, fetches))
}

fn mono_find_regs_param(inner: &Node, blocks: &[Block]) -> Res<(usize, Vec<Var>)> {
    let params = match &*inner.k() {
        Kind::Function(f) => f.pvars.clone().unwrap_or_default(),
        _ => Vec::new(),
    };
    let pids: HashSet<u64> = params.iter().map(var_id).collect();
    let mut hits: Vec<(u64, i64)> = Vec::new();
    let mut order: HashMap<u64, usize> = HashMap::new();
    for b in blocks {
        for st in &b.borrow().stats {
            if let Kind::Assign { targets, .. } = &*st.k() {
                for tg in targets.iter() {
                    if let Kind::Index { obj, .. } = &*tg.k() {
                        if let Kind::Name { var: Some(vv), .. } = &*obj.k() {
                            let id = var_id(vv);
                            if pids.contains(&id) {
                                if let Some(&idx) = order.get(&id) {
                                    hits[idx].1 += 1;
                                } else {
                                    order.insert(id, hits.len());
                                    hits.push((id, 1));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if hits.is_empty() {
        return Err(MvError::Lift(
            "cannot identify the register table of the run loop".into(),
        ));
    }
    let mut best = 0usize;
    for i in 1..hits.len() {
        if hits[i].1 > hits[best].1 {
            best = i;
        }
    }
    let vid = hits[best].0;
    let idx = params
        .iter()
        .position(|p| var_id(p) == vid)
        .ok_or_else(|| {
            MvError::Lift("cannot identify the register table of the run loop".into())
        })?;
    Ok((idx, params))
}

struct Liveness {
    allvars: Vec<Var>,
    state_vars: Vec<Var>,
    live: HashMap<u64, HashSet<u64>>,
    use_: HashMap<u64, HashSet<u64>>,
    defs: HashMap<u64, HashSet<u64>>,
    live_unit: HashMap<u64, HashSet<u64>>,
    vars: HashMap<u64, Var>,
}

fn mono_liveness(
    blocks: &[Block],
    factory: &Node,
    fetch: &Block,
    pcvar: &Var,
    fetches: &HashSet<u64>,
) -> Liveness {
    let mut use_: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut defs: HashMap<u64, HashSet<u64>> = HashMap::new();
    let mut allvars: HashSet<u64> = HashSet::new();
    let mut byid: HashMap<u64, Var> = HashMap::new();
    for b in blocks {
        let mut u: HashSet<u64> = HashSet::new();
        let mut d: HashSet<u64> = HashSet::new();
        let term = b.borrow().term.clone();
        match &term {
            Some(Term::Cond(e, _, _)) => mono_vars_in(e, &mut u, &mut byid),
            Some(Term::Ret(exprs)) => {
                for e in exprs {
                    mono_vars_in(e, &mut u, &mut byid);
                }
            }
            _ => {}
        }
        let stats = b.borrow().stats.clone();
        for s in stats.iter().rev() {
            let (su, sd) = mono_stat_uses_defs(s, &mut byid);
            for x in &sd {
                u.remove(x);
            }
            u.extend(su.iter().cloned());
            d.extend(sd.iter().cloned());
            allvars.extend(su.iter().cloned());
            allvars.extend(sd.iter().cloned());
        }
        allvars.extend(u.iter().cloned());
        use_.insert(b.borrow().id, u);
        defs.insert(b.borrow().id, d);
    }
    let mut live: HashMap<u64, HashSet<u64>> = blocks
        .iter()
        .map(|b| (b.borrow().id, HashSet::new()))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for b in blocks.iter().rev() {
            let id = b.borrow().id;
            let mut out: HashSet<u64> = HashSet::new();
            for s in b.borrow().succs() {
                out.extend(live.get(&s.borrow().id).cloned().unwrap_or_default());
            }
            let mut inn = use_.get(&id).cloned().unwrap_or_default();
            for x in out {
                if !defs.get(&id).map(|d| d.contains(&x)).unwrap_or(false) {
                    inn.insert(x);
                }
            }
            if inn != *live.get(&id).unwrap_or(&HashSet::new()) {
                live.insert(id, inn);
                changed = true;
            }
        }
    }
    let mut lu: HashMap<u64, HashSet<u64>> = blocks
        .iter()
        .map(|b| (b.borrow().id, HashSet::new()))
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for b in blocks.iter().rev() {
            let id = b.borrow().id;
            if fetches.contains(&id) {
                continue;
            }
            let mut out: HashSet<u64> = HashSet::new();
            for s in b.borrow().succs() {
                let sid = s.borrow().id;
                if !fetches.contains(&sid) {
                    out.extend(lu.get(&sid).cloned().unwrap_or_default());
                }
            }
            let mut inn = use_.get(&id).cloned().unwrap_or_default();
            for x in out {
                if !defs.get(&id).map(|d| d.contains(&x)).unwrap_or(false) {
                    inn.insert(x);
                }
            }
            if inn != *lu.get(&id).unwrap_or(&HashSet::new()) {
                lu.insert(id, inn);
                changed = true;
            }
        }
    }
    let fv: HashSet<u64> = match &*factory.k() {
        Kind::Function(f) => f
            .pvars
            .clone()
            .unwrap_or_default()
            .iter()
            .map(var_id)
            .collect(),
        _ => HashSet::new(),
    };
    let fetch_id = fetch.borrow().id;
    let pcid = var_id(pcvar);
    let mut state_vars: Vec<Var> = live
        .get(&fetch_id)
        .map(|s| {
            s.iter()
                .filter(|id| !fv.contains(*id) && **id != pcid)
                .filter_map(|id| byid.get(id).cloned())
                .collect()
        })
        .unwrap_or_default();
    state_vars.sort_by(|a, b| {
        var_name(a)
            .cmp(&var_name(b))
            .then_with(|| var_id(a).cmp(&var_id(b)))
    });
    let mut allvars_vec: Vec<Var> = allvars
        .iter()
        .filter_map(|id| byid.get(id).cloned())
        .collect();
    allvars_vec.sort_by(|a, b| {
        var_name(a)
            .cmp(&var_name(b))
            .then_with(|| var_id(a).cmp(&var_id(b)))
    });
    Liveness {
        allvars: allvars_vec,
        state_vars,
        live,
        use_,
        defs,
        live_unit: lu,
        vars: byid,
    }
}

fn mono_const_cond(e: &Node, env: &HashMap<u64, Value>) -> Option<bool> {
    let mut lookup = |n: &Node| -> Res<Value> {
        if let Kind::Name { var: Some(vv), .. } = &*n.k() {
            if let Some(val) = env.get(&var_id(vv)) {
                if !val.is_nil() {
                    return Ok(val.clone());
                }
            }
        }
        Err(MvError::NotConst)
    };
    match const_eval(e, &mut lookup) {
        Ok(v) => Some(v.truthy()),
        Err(_) => None,
    }
}

fn compile_multi(e: &Node) -> Option<MultiOp> {
    match &*e.k() {
        Kind::Vararg => Some(MultiOp::Vararg),
        Kind::Call { .. } | Kind::Method { .. } => Some(MultiOp::Call(Box::new(compile_call(e)))),
        _ => None,
    }
}

fn compile_exprlist(exprs: &[Node], want: Option<usize>) -> ExprListOp {
    let n = exprs.len();
    let mut items: Vec<ExprOp> = Vec::with_capacity(n);
    let mut tail: Option<MultiOp> = None;
    if n > 0 {
        for e in &exprs[..n - 1] {
            items.push(compile_expr(e));
        }
        let last = &exprs[n - 1];
        match compile_multi(last) {
            Some(m) => tail = Some(m),
            None => items.push(compile_expr(last)),
        }
    }
    ExprListOp { items, tail, want }
}

fn compile_call(e: &Node) -> CallOp {
    match &*e.k() {
        Kind::Method(d) => {
            let MethodData { obj, name, args } = &**d;
            CallOp::Method {
                obj: compile_expr(obj),
                name: name.clone(),
                key: PyKey::Str(Rc::from(name.as_str())),
                args: compile_exprlist(args, None),
            }
        }
        Kind::Call { func, args } => CallOp::Call {
            func: compile_expr(func),
            args: compile_exprlist(args, None),
        },
        _ => CallOp::Call {
            func: ExprOp::Raw(e.clone()),
            args: ExprListOp {
                items: Vec::new(),
                tail: None,
                want: None,
            },
        },
    }
}

fn compile_fields(fields: &[Field]) -> Vec<FieldOp> {
    let n = fields.len();
    let mut out: Vec<FieldOp> = Vec::with_capacity(n);
    for (i, Field(kind, key, val)) in fields.iter().enumerate() {
        if *kind == FieldKind::Pos {
            if i == n - 1 {
                if let Some(m) = compile_multi(val) {
                    out.push(FieldOp::PosMulti(m));
                    continue;
                }
            }
            out.push(FieldOp::Pos(compile_expr(val)));
        } else if *kind == FieldKind::Named {
            let pk = match key.as_ref().and_then(node_str) {
                Some(s) => PyKey::Str(s),
                None => PyKey::Nil,
            };
            out.push(FieldOp::Named(pk, compile_expr(val)));
        } else {
            let ko = key.as_ref().map(compile_expr);
            out.push(FieldOp::Expr(ko, compile_expr(val)));
        }
    }
    out
}

// prostone @ leakd.fr

fn compile_expr(e: &Node) -> ExprOp {
    match &*e.k() {
        Kind::Nil => ExprOp::Const(Value::Nil),
        Kind::TrueE => ExprOp::Const(Value::Bool(true)),
        Kind::FalseE => ExprOp::Const(Value::Bool(false)),
        Kind::Number(n) => ExprOp::Const(Value::Num(n.to_num())),
        Kind::Str(s) => ExprOp::Const(Value::Str(s.clone())),
        Kind::Name { name, var } => match var {
            Some(vv) => ExprOp::Local {
                var: vv.clone(),
                name: name.to_string(),
            },
            None => ExprOp::Global {
                name: name.to_string(),
                key: PyKey::Str(Rc::from(&**name)),
            },
        },
        Kind::Index { obj, key } => match &*key.k() {
            Kind::Number(n) => {
                let kv = Value::Num(n.to_num());
                ExprOp::IndexConst {
                    obj: Box::new(compile_expr(obj)),
                    key_pk: PyKey::from_value(&kv),
                    key: kv,
                }
            }
            Kind::Str(s) => {
                let kv = Value::Str(s.clone());
                ExprOp::IndexConst {
                    obj: Box::new(compile_expr(obj)),
                    key_pk: PyKey::from_value(&kv),
                    key: kv,
                }
            }
            _ => ExprOp::Index {
                obj: Box::new(compile_expr(obj)),
                key: Box::new(compile_expr(key)),
            },
        },
        Kind::Call { .. } | Kind::Method { .. } => ExprOp::Call(Box::new(compile_call(e))),
        Kind::BinOp { op, left, right } => {
            let l = Box::new(compile_expr(left));
            let r = Box::new(compile_expr(right));
            match op.as_str() {
                "and" => ExprOp::And(l, r),
                "or" => ExprOp::Or(l, r),
                "+" => ExprOp::BinOp {
                    op: BinOpKind::Add,
                    left: l,
                    right: r,
                },
                "-" => ExprOp::BinOp {
                    op: BinOpKind::Sub,
                    left: l,
                    right: r,
                },
                "*" => ExprOp::BinOp {
                    op: BinOpKind::Mul,
                    left: l,
                    right: r,
                },
                "==" => ExprOp::BinOp {
                    op: BinOpKind::Eq,
                    left: l,
                    right: r,
                },
                "~=" => ExprOp::BinOp {
                    op: BinOpKind::Ne,
                    left: l,
                    right: r,
                },
                "<" => ExprOp::BinOp {
                    op: BinOpKind::Lt,
                    left: l,
                    right: r,
                },
                "<=" => ExprOp::BinOp {
                    op: BinOpKind::Le,
                    left: l,
                    right: r,
                },
                ">" => ExprOp::BinOp {
                    op: BinOpKind::Gt,
                    left: l,
                    right: r,
                },
                ">=" => ExprOp::BinOp {
                    op: BinOpKind::Ge,
                    left: l,
                    right: r,
                },
                other => ExprOp::BinOp {
                    op: BinOpKind::Other(other.to_string()),
                    left: l,
                    right: r,
                },
            }
        }
        Kind::UnOp { op, operand } => {
            let operand_ = Box::new(compile_expr(operand));
            if *op == "not" {
                ExprOp::UnOp {
                    op: UnOpKind::Not,
                    operand: operand_,
                }
            } else {
                ExprOp::UnOp {
                    op: UnOpKind::Other((*op).to_string()),
                    operand: operand_,
                }
            }
        }
        Kind::Paren { expr } => compile_expr(expr),
        Kind::Vararg => ExprOp::Vararg,
        Kind::Function(_) => ExprOp::Closure(e.clone()),
        Kind::Table(fields) => ExprOp::Table(compile_fields(fields)),
        Kind::IfExpr(d) => {
            let IfExprData {
                conds,
                values,
                orelse,
            } = &**d;
            ExprOp::IfExpr {
                conds: conds.iter().map(compile_expr).collect(),
                values: values.iter().map(compile_expr).collect(),
                orelse: Box::new(compile_expr(orelse)),
            }
        }
        _ => ExprOp::Raw(e.clone()),
    }
}

fn compile_target(tg: &Node) -> Option<TargetOp> {
    match &*tg.k() {
        Kind::Name { name, var } => match var {
            Some(vv) => Some(TargetOp::Local(vv.clone())),
            None => Some(TargetOp::Global(name.to_string())),
        },
        Kind::Index { obj, key } => Some(TargetOp::Index(compile_expr(obj), compile_expr(key))),
        _ => None,
    }
}

fn compile_stats(stats: &[Node]) -> Vec<StmtOp> {
    stats.iter().map(compile_stat).collect()
}

fn compile_cfg(cfg: &CFG) -> CompiledCfg {
    let blocks = cfg.blocks();
    let index: HashMap<u64, usize> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.borrow().id, i))
        .collect();
    let entry = index.get(&cfg.entry.borrow().id).copied().unwrap_or(0);
    let mut program: Vec<CompiledBlock> = Vec::with_capacity(blocks.len());
    for b in &blocks {
        let bd = b.borrow();
        let body = compile_stats(&bd.stats);
        let term = match &bd.term {
            Some(Term::Jump(n)) => match index.get(&n.borrow().id) {
                Some(i) => TermOp::Jump(*i),
                None => TermOp::Invalid(n.borrow().id),
            },
            Some(Term::Cond(e, t, f)) => {
                let ti = index.get(&t.borrow().id).copied().unwrap_or(usize::MAX);
                let fi = index.get(&f.borrow().id).copied().unwrap_or(usize::MAX);
                TermOp::Cond(compile_expr(e), ti, fi)
            }
            Some(Term::Ret(exprs)) => TermOp::Ret(compile_exprlist(exprs, None)),
            _ => TermOp::Exit,
        };
        program.push(CompiledBlock { body, term });
    }
    CompiledCfg {
        blocks: program,
        entry,
    }
}

pub fn exec_compiled_function(
    eng: &mut Engine,
    func: &Node,
    cfg: Option<&Rc<CFG>>,
    body: &[Node],
    env: &mut Env,
) -> Res<()> {
    let key = (func.id, cfg.is_some());
    let cached = COMPILED_FUNCS.with(|c| c.borrow().get(&key).cloned());
    let compiled = match cached {
        Some(x) => x,
        None => {
            let x = match cfg {
                Some(c) => CompiledFunc::Cfg(Rc::new(compile_cfg(c))),
                None => CompiledFunc::Body(Rc::new(compile_stats(body))),
            };
            COMPILED_FUNCS.with(|c| {
                c.borrow_mut().insert(key, x.clone());
            });
            x
        }
    };
    match &compiled {
        CompiledFunc::Cfg(c) => eng.mono_exec_cfg(c, env),
        CompiledFunc::Body(b) => eng.mono_exec_body(b, env),
    }
}

fn compile_stat(s: &Node) -> StmtOp {
    match &*s.k() {
        Kind::Assign { targets, exprs } => {
            if targets.len() == 1 && exprs.len() == 1 {
                let single = !matches!(
                    &*exprs[0].k(),
                    Kind::Call { .. } | Kind::Method { .. } | Kind::Vararg
                );
                if single {
                    if let Kind::Name { name, var } = &*targets[0].k() {
                        match var {
                            Some(vv) => {
                                return StmtOp::AssignLocal {
                                    var: vv.clone(),
                                    expr: compile_expr(&exprs[0]),
                                }
                            }
                            None => {
                                return StmtOp::AssignGlobal {
                                    name: name.to_string(),
                                    expr: compile_expr(&exprs[0]),
                                }
                            }
                        }
                    }
                }
            }
            let mut tops: Vec<TargetOp> = Vec::with_capacity(targets.len());
            for tg in targets.iter() {
                match compile_target(tg) {
                    Some(t) => tops.push(t),
                    None => return StmtOp::Raw(s.clone()),
                }
            }
            StmtOp::Assign {
                targets: tops,
                exprs: compile_exprlist(exprs, Some(targets.len())),
            }
        }
        Kind::Local(l) => {
            let vars = l.vars.clone().unwrap_or_default();
            let exprs = if l.exprs.is_empty() {
                None
            } else {
                Some(compile_exprlist(&l.exprs, Some(l.names.len())))
            };
            StmtOp::Local { vars, exprs }
        }
        Kind::CallStat { call } => match &*call.k() {
            Kind::Call { .. } | Kind::Method { .. } => StmtOp::CallStat(compile_call(call)),
            _ => StmtOp::Raw(s.clone()),
        },
        Kind::CompoundAssign { op, target, expr } => {
            let expr_op = compile_expr(expr);
            match &*target.k() {
                Kind::Name { name, var } => {
                    let read = match var {
                        Some(vv) => ExprOp::Local {
                            var: vv.clone(),
                            name: name.to_string(),
                        },
                        None => ExprOp::Global {
                            name: name.to_string(),
                            key: PyKey::Str(Rc::from(&**name)),
                        },
                    };
                    let assign = match var {
                        Some(vv) => TargetOp::Local(vv.clone()),
                        None => TargetOp::Global(name.to_string()),
                    };
                    StmtOp::Compound {
                        target: CompoundTarget::Name { read, assign },
                        op: (*op).to_string(),
                        expr: expr_op,
                    }
                }
                Kind::Index { obj, key } => StmtOp::Compound {
                    target: CompoundTarget::Index {
                        obj: compile_expr(obj),
                        key: compile_expr(key),
                    },
                    op: (*op).to_string(),
                    expr: expr_op,
                },
                _ => StmtOp::Raw(s.clone()),
            }
        }
        Kind::If(st) => {
            let tests: Vec<ExprOp> = st.tests.iter().map(compile_expr).collect();
            let blocks: Vec<Vec<StmtOp>> = st.blocks.iter().map(|b| compile_stats(b)).collect();
            let orelse = st.orelse.as_ref().map(|b| compile_stats(b));
            StmtOp::If {
                tests,
                blocks,
                orelse,
            }
        }
        Kind::While { cond, body } => StmtOp::While {
            cond: compile_expr(cond),
            body: compile_stats(body),
        },
        Kind::Repeat { body, cond } => StmtOp::Repeat {
            body: compile_stats(body),
            cond: compile_expr(cond),
        },
        Kind::NumFor(st) => StmtOp::NumFor {
            var: st.vars.clone().unwrap_or_default().first().cloned(),
            start: compile_expr(&st.start),
            stop: compile_expr(&st.stop),
            step: st.step.as_ref().map(compile_expr),
            body: compile_stats(&st.body),
        },
        Kind::GenFor(st) => StmtOp::GenFor {
            vars: st.vars.clone().unwrap_or_default(),
            exprs: compile_exprlist(&st.exprs, Some(3)),
            body: compile_stats(&st.body),
        },
        Kind::Do { body } => StmtOp::Do(compile_stats(body)),
        Kind::Return { exprs } => StmtOp::Return(compile_exprlist(exprs, None)),
        Kind::Break => StmtOp::BreakOp,
        Kind::Continue => StmtOp::ContinueOp,
        Kind::LocalFunction(st) => StmtOp::LocalFunction {
            var: st.vars.clone().unwrap_or_default().first().cloned(),
            func: st.func.clone(),
        },
        Kind::FunctionStat { target, func, .. } => match compile_target(target) {
            Some(t) => StmtOp::FunctionStat {
                target: t,
                func: func.clone(),
            },
            None => StmtOp::Raw(s.clone()),
        },
        Kind::Comment { .. } => StmtOp::Comment,
        _ => StmtOp::Raw(s.clone()),
    }
}

impl RunLoop {
    fn new(eng: &mut Engine, elem: i64) -> Res<RunLoop> {
        let (inner, el) = eng.element_inner(elem)?;
        eng.info_for(&inner)?;
        let cfg_rc = match eng.finfo.get(&inner.id).and_then(|fi| fi.cfg.clone()) {
            Some(c) => c,
            None => return Err(MvError::Lift("run loop is not a flattened function".into())),
        };
        let cfg = (*cfg_rc).clone();
        let blocks = cfg.clone().compute_preds();
        let (blocks, fetch, pcvar, codevar, instvar, fetches) = mono_find_fetch(&cfg, blocks)?;
        let (regs_index, params) = mono_find_regs_param(&inner, &blocks)?;
        let lv = mono_liveness(&blocks, &el, &fetch, &pcvar, &fetches);
        let mut index: HashMap<u64, usize> = HashMap::new();
        for (i, b) in blocks.iter().enumerate() {
            index.insert(b.borrow().id, i);
        }
        let fetch_idx = *index
            .get(&fetch.borrow().id)
            .ok_or_else(|| MvError::Lift("run loop: fetch block missing".into()))?;
        let entry_idx = *index
            .get(&cfg.entry.borrow().id)
            .ok_or_else(|| MvError::Lift("run loop: entry block missing".into()))?;
        let mut program: Vec<CompiledBlock> = Vec::with_capacity(blocks.len());
        for b in &blocks {
            let bd = b.borrow();
            let body = compile_stats(&bd.stats);
            let term = match &bd.term {
                Some(Term::Jump(n)) => match index.get(&n.borrow().id) {
                    Some(i) => TermOp::Jump(*i),
                    None => TermOp::Invalid(n.borrow().id),
                },
                Some(Term::Cond(e, t, f)) => {
                    let ti = index.get(&t.borrow().id).copied().unwrap_or(usize::MAX);
                    let fi = index.get(&f.borrow().id).copied().unwrap_or(usize::MAX);
                    TermOp::Cond(compile_expr(e), ti, fi)
                }
                Some(Term::Ret(exprs)) => TermOp::Ret(compile_exprlist(exprs, None)),
                _ => TermOp::Exit,
            };
            program.push(CompiledBlock { body, term });
        }
        let is_fetch: Vec<bool> = blocks
            .iter()
            .map(|b| fetches.contains(&b.borrow().id))
            .collect();
        Ok(RunLoop {
            inner,
            factory: el,
            cfg,
            blocks,
            fetch,
            pcvar,
            codevar,
            instvar,
            fetches,
            regs_index,
            params,
            allvars: lv.allvars,
            state_vars: lv.state_vars,
            live: lv.live,
            use_: lv.use_,
            defs: lv.defs,
            live_unit: lv.live_unit,
            vars: lv.vars,
            summaries: RefCell::new(HashMap::new()),
            relevant: RefCell::new(HashMap::new()),
            index,
            fetch_idx,
            entry_idx,
            program,
            is_fetch,
        })
    }

    fn is_vararg(&self) -> bool {
        match &*self.inner.k() {
            Kind::Function(f) => f.is_vararg,
            _ => false,
        }
    }

    fn summary(&self, b: &Block) -> Summary {
        let id = b.borrow().id;
        if let Some(s) = self.summaries.borrow().get(&id) {
            return s.clone();
        }
        let mut ub: HashSet<u64> = HashSet::new();
        let mut db: HashSet<u64> = HashSet::new();
        let mut ops: Vec<(Var, Option<PyKey>)> = Vec::new();
        let stats = b.borrow().stats.clone();
        for st in &stats {
            let (su, sd) = mono_stat_uses_defs(st, &mut HashMap::new());
            for x in &su {
                if !db.contains(x) {
                    ub.insert(*x);
                }
            }
            db.extend(sd.iter().cloned());
            if let Kind::Assign { targets, exprs } = &*st.k() {
                if targets.len() == 1 && exprs.len() == 1 {
                    if let Kind::Name { var: Some(tv), .. } = &*targets[0].k() {
                        if let Kind::Index { obj, key } = &*exprs[0].k() {
                            if let Kind::Name { var: Some(ov), .. } = &*obj.k() {
                                if var_id(ov) == var_id(&self.instvar) {
                                    if let Kind::Number(n) = &*key.k() {
                                        ops.push((
                                            tv.clone(),
                                            Some(PyKey::from_value(&Value::Num(n.to_num()))),
                                        ));
                                        continue;
                                    }
                                }
                            }
                        }
                        ops.push((tv.clone(), None));
                    }
                }
            }
        }
        let mut cv: HashSet<u64> = HashSet::new();
        if let Some(Term::Cond(e, _, _)) = &b.borrow().term {
            mono_vars_in(e, &mut cv, &mut HashMap::new());
        }
        let r = Summary { ub, db, ops, cv };
        self.summaries.borrow_mut().insert(id, r.clone());
        r
    }

    fn dispatch(
        &self,
        inst: &Value,
    ) -> (
        Block,
        HashMap<u64, Value>,
        HashSet<u64>,
        HashSet<u64>,
        HashSet<u64>,
    ) {
        let mut b = self.fetch.clone();
        let mut env: HashMap<u64, Value> = HashMap::new();
        let mut used: HashSet<u64> = HashSet::new();
        let mut defined: HashSet<u64> = HashSet::new();
        let mut seen: HashSet<u64> = HashSet::new();
        loop {
            let id = b.borrow().id;
            if seen.contains(&id) {
                break;
            }
            seen.insert(id);
            let s = self.summary(&b);
            if !s.ub.is_empty() {
                for x in &s.ub {
                    if !defined.contains(x) {
                        used.insert(*x);
                    }
                }
            }
            defined.extend(s.db.iter().cloned());
            for (var, field) in &s.ops {
                match field {
                    Some(field) => {
                        let val = match inst {
                            Value::Table(t) => {
                                t.borrow().hash.get(field).cloned().unwrap_or(Value::Nil)
                            }
                            _ => Value::Nil,
                        };
                        env.insert(var_id(var), val);
                    }
                    None => {
                        env.remove(&var_id(var));
                    }
                }
            }
            let term = b.borrow().term.clone();
            match &term {
                Some(Term::Cond(e, t, f)) => match mono_const_cond(e, &env) {
                    Some(v) => {
                        used.extend(s.cv.iter().cloned());
                        b = if v { t.clone() } else { f.clone() };
                    }
                    None => break,
                },
                _ => break,
            }
        }
        (b, env, used, defined, seen)
    }

    fn handler_key(&self, inst: Option<&Value>) -> Option<u64> {
        match inst {
            Some(Value::Table(_)) => Some(self.dispatch(inst.unwrap()).0.borrow().id),
            _ => None,
        }
    }

    fn relevant_state(&self, inst: Option<&Value>) -> Vec<Var> {
        if !matches!(inst, Some(Value::Table(_))) {
            return self.state_vars.clone();
        }
        let (b, env, used, defined, seen) = self.dispatch(inst.unwrap());
        let bid = b.borrow().id;
        let mut kv: Vec<(String, String)> = env
            .iter()
            .map(|(id, val)| {
                (
                    self.vars.get(id).map(var_name).unwrap_or_default(),
                    display(val),
                )
            })
            .collect();
        kv.sort();
        let key = (bid, kv);
        if let Some(r) = self.relevant.borrow().get(&key) {
            return r.clone();
        }
        let only_self = seen.len() == 1 && seen.contains(&bid);
        let is_fetch = Rc::ptr_eq(&b, &self.fetch);
        let mut lu: HashSet<u64> = if !self.fetches.contains(&bid) || (is_fetch && only_self) {
            self.live_unit.get(&bid).cloned().unwrap_or_default()
        } else {
            HashSet::new()
        };
        if is_fetch && only_self {
            lu = self.live.get(&bid).cloned().unwrap_or_default();
        }
        let mut live: HashSet<u64> = HashSet::new();
        for x in &lu {
            if !defined.contains(x) {
                live.insert(*x);
            }
        }
        for x in &used {
            if !defined.contains(x) {
                live.insert(*x);
            }
        }
        let r: Vec<Var> = self
            .state_vars
            .iter()
            .filter(|vv| live.contains(&var_id(vv)))
            .cloned()
            .collect();
        self.relevant.borrow_mut().insert(key, r.clone());
        r
    }
}

// By LeakD - leakd.fr

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum MonoHook {
    None,
    Setup,
}

#[derive(Default)]
pub struct MonoFrame {
    pub loop_env: Vec<(Var, Value)>,
    pub loop_cells: Option<PyDict<u64, Cell>>,
    pub loop_params: Vec<Value>,
    pub env_missing: Option<Vec<Var>>,
    pub init_state: MonoStateMap,
    pub ctx: Option<Rc<RefCell<MonoLiftCtx>>>,
}

pub struct MonoLiftCtx {
    pub nodes: HashMap<MonoNodeKey, Block>,
    pub work: Vec<(Block, i64, MonoStateMap, Option<(i64, Rc<SymMulti>)>)>,
}

pub struct MonoState {
    pub hook: MonoHook,
    pub captured: Option<(Value, Vec<Value>)>,
    pub loop_loop: Rc<RunLoop>,
    pub frames: HashMap<u64, MonoFrame>,
    pub keyed_handlers: HashSet<u64>,
    pub standins: Vec<(FrameRef, Block, MonoUnitArgs)>,
}

pub fn frame_ref_id(fr: &FrameRef) -> u64 {
    Rc::as_ptr(fr) as *const u8 as u64
}

fn mono_state_ref(eng: &Engine) -> Option<&MonoState> {
    eng.mono_state
        .as_ref()
        .and_then(|b| b.downcast_ref::<MonoState>())
}

impl Engine {
    fn mono_mut(&mut self) -> &mut MonoState {
        self.mono_state
            .as_mut()
            .and_then(|b| b.downcast_mut::<MonoState>())
            .expect("mono state installed")
    }

    fn mono_loop(&self) -> Rc<RunLoop> {
        mono_state_ref(self)
            .expect("mono state installed")
            .loop_loop
            .clone()
    }
}

pub fn mono_call_hook(eng: &mut Engine, fn_: &Value, args: &[Value]) -> Res<Option<Vec<Value>>> {
    let active = mono_state_ref(eng)
        .map(|s| s.hook == MonoHook::Setup)
        .unwrap_or(false);
    if !active {
        return Ok(None);
    }
    let is_loop = match fn_ {
        Value::Func(hf) => {
            let b = hf.borrow();
            b.kind == "elem" && b.elem == Some(eng.loop_elem)
        }
        Value::Closure(c) => {
            let rl = eng.mono_loop();
            Rc::ptr_eq(&c.func, &rl.inner)
        }
        _ => false,
    };
    if is_loop {
        let st = eng.mono_mut();
        st.captured = Some((fn_.clone(), args.to_vec()));
        return Err(MvError::PathEnd("loop".into()));
    }
    Ok(None)
}

pub enum MonoIrItem {
    Stat(Node),
    Branch(Node, bool),
}

pub enum MonoOutcome {
    Next {
        pc: i64,
        state: MonoStateMap,
        multi: Option<(i64, Rc<SymMulti>)>,
        nk: HashMap<i64, Value>,
    },
    Ret(Vec<Node>),
    Exit,
    Error(Node),
    Crash,
}

pub struct MonoPath {
    pub decisions: Vec<bool>,
    pub ir: Vec<MonoIrItem>,
    pub outcome: MonoOutcome,
}

enum MonoRunEnd {
    Fetch,
    Ret(Vec<Value>),
}

fn mono_pc_text(pc: Option<i64>) -> String {
    match pc {
        Some(p) => p.to_string(),
        None => "None".to_string(),
    }
}

fn mono_int(v: &Value) -> Option<i64> {
    match v {
        Value::Num(Num::Int(i)) => Some((*i).to_i128() as i64),
        Value::Num(Num::Float(f)) if f.is_finite() => Some(*f as i64),
        _ => None,
    }
}

#[inline]
fn mono_set_local(env: &mut Env, var: &Var, val: Value) {
    let id = var_id(var);
    match env.vars.get_mut(&id) {
        Some(c) => cell_set(c, val),
        None => env.vars.set(id, cell(val)),
    }
}

fn mono_norm_key(v: &Value) -> Value {
    match v {
        Value::Num(Num::Float(f)) if f.fract() == 0.0 && f.is_finite() && f.abs() < 1.7e38 => {
            Value::Num(Num::Int(Int128::from_i128(*f as i128)))
        }
        other => other.clone(),
    }
}

fn mono_binop_name(op: &BinOpKind) -> &str {
    match op {
        BinOpKind::Add => "+",
        BinOpKind::Sub => "-",
        BinOpKind::Mul => "*",
        BinOpKind::Eq => "==",
        BinOpKind::Ne => "~=",
        BinOpKind::Lt => "<",
        BinOpKind::Le => "<=",
        BinOpKind::Gt => ">",
        BinOpKind::Ge => ">=",
        BinOpKind::Other(s) => s.as_str(),
    }
}

fn mono_multi_same(a: &Option<(i64, Rc<SymMulti>)>, b: &Option<(i64, Rc<SymMulti>)>) -> bool {
    match (a, b) {
        (Some((ab, am)), Some((bb, bm))) => ab == bb && Rc::ptr_eq(am, bm),
        (None, None) => true,
        _ => false,
    }
}

fn mono_same_identity(a: Option<&Value>, b: Option<&Value>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(Value::Sym(x)), Some(Value::Sym(y))) => Rc::ptr_eq(x, y),
        (Some(Value::Lin(x)), Some(Value::Lin(y))) => Rc::ptr_eq(x, y),
        (Some(Value::SymMulti(x)), Some(Value::SymMulti(y))) => Rc::ptr_eq(x, y),
        (Some(x), Some(y)) => raw_equal(x, y),
        _ => false,
    }
}

fn mono_regular(paths: &[MonoPath]) -> bool {
    for p in paths {
        if matches!(p.outcome, MonoOutcome::Error(_)) {
            return false;
        }
        for item in &p.ir {
            let n = match item {
                MonoIrItem::Branch(_, _) => continue,
                MonoIrItem::Stat(n) => n,
            };
            for x in walk(n) {
                if let Kind::Call { func, .. } = &*x.k() {
                    if let Kind::Name { name, var: None } = &*func.k() {
                        if IRREGULAR_CALLS.contains(&&**name) {
                            return false;
                        }
                    }
                }
                if let Kind::Index { key, .. } = &*x.k() {
                    if let Kind::Str(s) = &*key.k() {
                        if s.as_ref() == "__iter"
                            || s.as_ref() == "__call"
                            || s.as_ref() == "__index"
                        {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

fn mono_next_guess(guesses: &[String], n: usize) -> Option<Vec<String>> {
    let mut g: Vec<String> = guesses.to_vec();
    while g.len() < n {
        g.push("number".to_string());
    }
    g.truncate(n);
    for i in (0..n).rev() {
        let k = TYPE_CANDIDATES.iter().position(|t| *t == g[i]).unwrap_or(0);
        if k + 1 < TYPE_CANDIDATES.len() {
            g[i] = TYPE_CANDIDATES[k + 1].to_string();
            for item in g.iter_mut().skip(i + 1) {
                *item = "number".to_string();
            }
            return Some(g);
        }
    }
    None
}

fn mono_hashes_strings(ir: &[IrItem]) -> bool {
    for item in ir {
        let node = match item {
            IrItem::Branch(_, _) => continue,
            IrItem::Stat(n) => n,
            IrItem::Snap(None) => continue,
            IrItem::Snap(Some(n)) => n,
        };
        for x in walk(node) {
            if let Kind::Call { func, .. } = &*x.k() {
                if let Kind::Index { obj, key } = &*func.k() {
                    if let Kind::Name { name, .. } = &*obj.k() {
                        if &**name == "string" || &**name == "bit32" {
                            if let Kind::Str(s) = &*key.k() {
                                if HASHING_CALLS.contains(&s.as_ref()) {
                                    return true;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    false
}

impl Engine {
    pub fn mono_setup_frame(&mut self, closure: Value) -> Res<FrameRef> {
        let fr = self.new_frame(closure.clone());
        fr.borrow_mut().new_vm = false;
        let args_var = fr.borrow().args_var.clone();
        let rl = self.mono_loop();
        {
            let st = self.mono_mut();
            st.hook = MonoHook::Setup;
            st.captured = None;
        }
        self.call_hook_active = true;
        self.ir = Vec::new();
        self.decisions = Vec::new();
        self.dpos = 0;
        self.new_points = Vec::new();
        self.current_frame = None;
        self.gen += 1;
        let call_res = self.call(
            closure.clone(),
            vec![Value::SymMulti(Rc::new(SymMulti {
                var: args_var.clone(),
                offset: 0,
            }))],
        );
        self.call_hook_active = false;
        {
            let st = self.mono_mut();
            st.hook = MonoHook::None;
        }
        match call_res {
            Ok(_) => {}
            Err(MvError::PathEnd(_)) => {}
            Err(e) => return Err(e),
        }
        let captured = self.mono_mut().captured.take();
        let (fn_, args) = match captured {
            Some(x) => x,
            None => {
                return Err(MvError::Lift(
                    "VM closure did not reach the run loop".into(),
                ))
            }
        };
        let ri = rl.regs_index;
        let regs_obj = if ri < args.len() {
            args[ri].clone()
        } else {
            Value::Nil
        };
        let regs_obj = match regs_obj {
            Value::Table(t) => t,
            _ => return Err(MvError::Lift("register table is not a table".into())),
        };
        let mut keys: Vec<i128> = {
            let b = regs_obj.borrow();
            b.hash
                .keys()
                .into_iter()
                .filter_map(|k| match k {
                    PyKey::Int(i) => Some(i),
                    _ => None,
                })
                .collect()
        };
        keys.sort();
        for k in keys {
            let val = regs_obj
                .borrow()
                .hash
                .get(&PyKey::Int(k))
                .cloned()
                .unwrap_or(Value::Nil);
            let e = self.to_ir(&val)?;
            let regs = fr.borrow().regs.clone();
            let var = regs.borrow_mut().var(k as i64);
            fr.borrow_mut()
                .entry_ir
                .push(Assign(vec![v(&var)], vec![e]));
            if let Value::Sym(s) = &val {
                if let Kind::SelectN { var: sv, index } = &*s.e.k() {
                    if var_id(sv) == var_id(&args_var) {
                        let cur = fr.borrow().numparams;
                        fr.borrow_mut().numparams = cur.max(*index as usize);
                    }
                }
            }
        }
        let mut args = args;
        if ri < args.len() {
            args[ri] = Value::RegFile(fr.borrow().regs.clone());
        }
        let mut loop_env: Vec<(Var, Value)> = Vec::new();
        let mut loop_cells: Option<PyDict<u64, Cell>> = None;
        match &fn_ {
            Value::Func(hf) => {
                let (hobj, hboxes) = {
                    let b = hf.borrow();
                    (b.obj.clone(), b.boxes.clone())
                };
                let pv = match &*rl.factory.k() {
                    Kind::Function(f) => f.pvars.clone().unwrap_or_default(),
                    _ => Vec::new(),
                };
                if !pv.is_empty() {
                    loop_env.push((pv[0].clone(), hobj.unwrap_or(Value::Nil)));
                }
                if pv.len() >= 2 {
                    loop_env.push((pv[1].clone(), hboxes.unwrap_or(Value::Nil)));
                }
            }
            Value::Closure(c) => {
                loop_cells = Some(c.env.clone());
            }
            _ => {}
        }
        fr.borrow_mut().loop_args = args.clone();
        {
            let fid = frame_ref_id(&fr);
            let st = self.mono_mut();
            let mf = st.frames.entry(fid).or_default();
            mf.loop_env = loop_env;
            mf.loop_cells = loop_cells;
            mf.loop_params = args;
        }
        Ok(fr)
    }

    pub fn mono_make_env(&mut self, fr: &FrameRef, values: Option<&MonoStateMap>) -> Res<Env> {
        let rl = self.mono_loop();
        let fid = frame_ref_id(fr);
        let mut env = Env::new();
        let st = self.mono_mut();
        let mf = st
            .frames
            .get_mut(&fid)
            .ok_or_else(|| MvError::Lift("mono frame state missing".into()))?;
        if let Some(cells) = &mf.loop_cells {
            env.vars = cells.clone();
        } else {
            for (var, val) in &mf.loop_env {
                env.vars.set(var_id(var), cell(val.clone()));
            }
        }
        if mf.env_missing.is_none() {
            let mut miss: Vec<Var> = Vec::new();
            for vv in &rl.allvars {
                let id = var_id(vv);
                if !env.vars.contains(&id) && !miss.iter().any(|m| var_id(m) == id) {
                    miss.push(vv.clone());
                }
            }
            mf.env_missing = Some(miss);
        }
        let miss = mf.env_missing.clone().unwrap_or_default();
        match values {
            None => {
                for vv in &miss {
                    env.vars.set(var_id(vv), cell(Value::Nil));
                }
            }
            Some(vals) => {
                for vv in &miss {
                    let val = vals.get(&var_id(vv)).cloned().unwrap_or(Value::Nil);
                    env.vars.set(var_id(vv), cell(val));
                }
            }
        }
        if values.is_none() {
            for (i, var) in rl.params.iter().enumerate() {
                let a = mf.loop_params.get(i).cloned().unwrap_or(Value::Nil);
                env.vars.set(var_id(var), cell(a));
            }
        }
        if rl.is_vararg() {
            let n = rl.params.len().min(mf.loop_params.len());
            env.varargs = mf.loop_params[n..].to_vec();
        }
        Ok(env)
    }

    pub fn mono_lift(&mut self, closure: Value) -> Res<FrameRef> {
        let n = self.frames.len();
        let r = self.mono_lift_impl(closure);
        if r.is_err() {
            let tail: Vec<FrameRef> = self.frames.drain(n..).collect();
            let mut kept: Vec<FrameRef> = Vec::new();
            for fr in tail {
                if fr.borrow().cfg.is_none() {
                    let cid = oid(&fr.borrow().closure);
                    self.frame_of.remove(&cid);
                    self.dead_frames.push(fr);
                } else {
                    kept.push(fr);
                }
            }
            self.frames.extend(kept);
        }
        r
    }

    fn mono_lift_impl(&mut self, closure: Value) -> Res<FrameRef> {
        let fr = self.mono_setup_frame(closure.clone())?;
        self.frames.push(fr.clone());
        self.frame_of.insert(oid(&closure), fr.clone());
        let hints: Rc<RefCell<HashMap<u64, HashMap<i64, Value>>>> =
            Rc::new(RefCell::new(HashMap::new()));
        self.hints = hints.clone();
        fr.borrow_mut().hints = hints;
        let ctx = Rc::new(RefCell::new(MonoLiftCtx {
            nodes: HashMap::new(),
            work: Vec::new(),
        }));
        {
            let fid = frame_ref_id(&fr);
            let st = self.mono_mut();
            let mf = st.frames.entry(fid).or_default();
            mf.ctx = Some(ctx.clone());
        }
        let ir = fr.borrow().entry_ir.clone();
        let entry = new_block(fresh_copy_list(&ir));
        let first = new_block(Vec::new());
        entry.borrow_mut().term = Some(Term::Jump(first.clone()));
        self.mono_lift_unit(&fr, &first, None, &None, &None, &ctx)?;
        self.mono_drain(&fr, &ctx)?;
        fr.borrow_mut().cfg = Some(CFG::new(entry));
        Ok(fr)
    }

    pub fn mono_drain(&mut self, fr: &FrameRef, ctx: &Rc<RefCell<MonoLiftCtx>>) -> Res<()> {
        loop {
            let item = {
                let mut c = ctx.borrow_mut();
                c.work.pop()
            };
            let (b, pc, state, multi) = match item {
                Some(x) => x,
                None => break,
            };
            self.mono_lift_unit(fr, &b, Some(pc), &Some(state), &multi, ctx)?;
        }
        Ok(())
    }

    pub fn mono_drain_pending(&mut self) -> Res<()> {
        while !self.pending.is_empty() {
            let c = self.pending.remove(0);
            if self.frame_of.contains_key(&oid(&c)) {
                continue;
            }
            self.mono_lift(c)?;
        }
        Ok(())
    }

    pub fn mono_vm_key(&self) -> Option<String> {
        let mut vals: Vec<String> = Vec::new();
        for keys in self.fox_keys.values() {
            for v in keys.values() {
                if let Value::Str(s) = v {
                    vals.push(s.to_string());
                }
            }
        }
        if vals.is_empty() {
            return None;
        }
        let mut best: Option<(usize, &String)> = None;
        for candidate in &vals {
            let n = vals.iter().filter(|x| *x == candidate).count();
            if best.map(|(bn, _)| n > bn).unwrap_or(true) {
                best = Some((n, candidate));
            }
        }
        best.map(|(_, s)| s.clone())
    }

    pub fn mono_lift_unit(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        pc: Option<i64>,
        state: &Option<MonoStateMap>,
        multi: &Option<(i64, Rc<SymMulti>)>,
        ctx: &Rc<RefCell<MonoLiftCtx>>,
    ) -> Res<()> {
        let nst = self.mono_mut().standins.len();
        let r = self.mono_lift_unit_impl(fr, blk, pc, state, multi, ctx);
        let keep = {
            let st = self.mono_mut();
            st.standins.len() != nst
                && st
                    .standins
                    .last()
                    .map(|s| Rc::ptr_eq(&s.1, blk))
                    .unwrap_or(false)
        };
        if !keep {
            let id = blk.borrow().id;
            self.hints.borrow_mut().remove(&id);
        }
        r
    }

    fn mono_lift_unit_impl(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        pc: Option<i64>,
        state: &Option<MonoStateMap>,
        multi: &Option<(i64, Rc<SymMulti>)>,
        ctx: &Rc<RefCell<MonoLiftCtx>>,
    ) -> Res<()> {
        let prefix = fr.borrow().prefix.clone();
        let keys = match pc {
            Some(p) => self.fox_keys.get(&(prefix, p)).cloned(),
            None => None,
        };
        if keys.is_none() {
            let mut hk: Option<u64> = None;
            if let (Some(p), Some(st)) = (pc, state) {
                let rl = self.mono_loop();
                if let Some(Value::Table(code)) = st.get(&var_id(&rl.codevar)) {
                    let inst = hget(code, &Value::Num(Num::Int(Int128::from_i128(p as i128))));
                    hk = rl.handler_key(inst.as_ref());
                }
            }
            let probe = hk
                .map(|h| self.mono_mut().keyed_handlers.contains(&h))
                .unwrap_or(false);
            let res = self.mono_plain_unit(fr, blk, pc, state, multi, ctx, probe);
            match res {
                Ok(()) => return Ok(()),
                Err(MvError::KeyNeeded(kn)) => {
                    if let Some(h) = hk {
                        self.mono_mut().keyed_handlers.insert(h);
                    }
                    let done = self.mono_try_keys(fr, blk, pc, state, multi, ctx, &kn)?;
                    if done {
                        return Ok(());
                    }
                    let mut kn = kn;
                    if probe {
                        let empty: HashMap<i64, Value> = HashMap::new();
                        match self.mono_lift_unit2(fr, blk, pc, state, multi, ctx, &empty) {
                            Ok(()) => return Ok(()),
                            Err(MvError::KeyNeeded(kn2)) => kn = kn2,
                            Err(e) => return Err(e),
                        }
                    }
                    let rid = self.key_requests.len();
                    let p = pc.ok_or_else(|| {
                        MvError::Lift("key stand-in without a program counter".into())
                    })?;
                    self.key_requests
                        .push((fr.borrow().prefix.clone(), p, kn.clone()));
                    let unit = MonoUnitArgs {
                        pc,
                        state: state.clone(),
                        multi: multi.clone(),
                    };
                    self.mono_mut()
                        .standins
                        .push((fr.clone(), blk.clone(), unit));
                    let regs = fr.borrow().regs.clone();
                    let mut args = vec![Number(Num::Int(Int128::from_i128(rid as i128)))];
                    for r in &kn {
                        let var = regs.borrow_mut().var(*r);
                        args.push(v(&var));
                    }
                    blk.borrow_mut().stats = vec![CallStat(Call(Name("__MV_FOXKEY", None), args))];
                    blk.borrow_mut().term = Some(Term::Exit);
                    return Ok(());
                }
                Err(e) => return Err(e),
            }
        }
        let keys = keys.unwrap();
        match self.mono_lift_keyed(fr, blk, pc, state, multi, ctx, &keys) {
            Ok(()) => Ok(()),
            Err(MvError::KeyNeeded(_)) => Err(MvError::Lift(format!(
                "pc {}: encrypted data does not decode with the evaluated key",
                mono_pc_text(pc)
            ))),
            Err(e) => Err(e),
        }
    }

    fn mono_try_keys(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        pc: Option<i64>,
        state: &Option<MonoStateMap>,
        multi: &Option<(i64, Rc<SymMulti>)>,
        ctx: &Rc<RefCell<MonoLiftCtx>>,
        kn: &[i64],
    ) -> Res<bool> {
        let h = self
            .hints
            .borrow()
            .get(&blk.borrow().id)
            .cloned()
            .unwrap_or_default();
        if !kn.is_empty() && kn.iter().all(|r| matches!(h.get(r), Some(Value::Str(_)))) {
            let mut keys: HashMap<i64, Value> = HashMap::new();
            for r in kn {
                keys.insert(*r, h.get(r).cloned().unwrap_or(Value::Nil));
            }
            match self.mono_lift_keyed(fr, blk, pc, state, multi, ctx, &keys) {
                Ok(()) => return Ok(true),
                Err(MvError::KeyNeeded(_)) | Err(MvError::Lift(_)) => {}
                Err(e) => return Err(e),
            }
        }
        if let Some(key) = self.mono_vm_key() {
            let mut keys: HashMap<i64, Value> = HashMap::new();
            for r in kn {
                keys.insert(*r, Value::Str(Rc::from(key.as_str())));
            }
            match self.mono_lift_keyed(fr, blk, pc, state, multi, ctx, &keys) {
                Ok(()) => return Ok(true),
                Err(MvError::KeyNeeded(_)) | Err(MvError::Lift(_)) => {}
                Err(e) => return Err(e),
            }
        }
        Ok(false)
    }

    fn mono_plain_unit(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        pc: Option<i64>,
        state: &Option<MonoStateMap>,
        multi: &Option<(i64, Rc<SymMulti>)>,
        ctx: &Rc<RefCell<MonoLiftCtx>>,
        probe: bool,
    ) -> Res<()> {
        let empty: HashMap<i64, Value> = HashMap::new();
        if probe {
            let saved = self.max_ir;
            self.max_ir = KEY_PROBE_IR;
            let r = self.mono_lift_unit2(fr, blk, pc, state, multi, ctx, &empty);
            self.max_ir = saved;
            match r {
                Ok(()) => return Ok(()),
                Err(MvError::Lift(_)) => {}
                Err(e) => return Err(e),
            }
        }
        self.mono_lift_unit2(fr, blk, pc, state, multi, ctx, &empty)
    }

    fn mono_lift_keyed(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        pc: Option<i64>,
        state: &Option<MonoStateMap>,
        multi: &Option<(i64, Rc<SymMulti>)>,
        ctx: &Rc<RefCell<MonoLiftCtx>>,
        keys: &HashMap<i64, Value>,
    ) -> Res<()> {
        self.keyed_unit = true;
        let steps = self.max_steps;
        self.max_steps = crate::vm::enginelift::KEYED_LOAD_STEPS;
        let r = self.mono_lift_unit2(fr, blk, pc, state, multi, ctx, keys);
        self.keyed_unit = false;
        self.max_steps = steps;
        r
    }

    fn mono_lift_unit2(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        pc: Option<i64>,
        state: &Option<MonoStateMap>,
        multi: &Option<(i64, Rc<SymMulti>)>,
        ctx: &Rc<RefCell<MonoLiftCtx>>,
        known: &HashMap<i64, Value>,
    ) -> Res<()> {
        let hints_in = self
            .hints
            .borrow()
            .get(&blk.borrow().id)
            .cloned()
            .unwrap_or_default();
        let mut guesses: Vec<String> = Vec::new();
        let mut tried = 0usize;
        let mut paths: Option<Vec<MonoPath>>;
        let mut journal: Option<Vec<JournalEntry>>;
        let mut ntypes: usize;
        loop {
            let res = self.mono_explore(
                fr,
                pc,
                state,
                multi,
                known,
                Some(guesses.clone()),
                &hints_in,
            );
            match res {
                Ok((p, j, n)) => {
                    paths = Some(p);
                    journal = j;
                    ntypes = n;
                }
                Err(e) => {
                    if self.type_calls == 0 {
                        return Err(e);
                    }
                    paths = None;
                    journal = None;
                    ntypes = self.type_calls;
                }
            }
            if paths.is_some() && (ntypes == 0 || mono_regular(paths.as_ref().unwrap())) {
                break;
            }
            let nxt = mono_next_guess(&guesses, ntypes);
            tried += 1;
            if nxt.is_none() || tried > 24 {
                if let Some(j) = &journal {
                    self.rollback(j)?;
                }
                let (p, _, _) = self.mono_explore(fr, pc, state, multi, known, None, &hints_in)?;
                paths = Some(p);
                break;
            }
            if let Some(j) = &journal {
                self.rollback(j)?;
            }
            guesses = nxt.unwrap();
        }
        self.current_frame = None;
        self.type_syms = None;
        self.type_guesses = None;
        self.mono_build_tree(fr, blk, paths.as_ref().unwrap(), ctx)
    }

    fn mono_explore(
        &mut self,
        fr: &FrameRef,
        pc: Option<i64>,
        state_in: &Option<MonoStateMap>,
        multi_in: &Option<(i64, Rc<SymMulti>)>,
        known: &HashMap<i64, Value>,
        guesses: Option<Vec<String>>,
        hints_in: &HashMap<i64, Value>,
    ) -> Res<(Vec<MonoPath>, Option<Vec<JournalEntry>>, usize)> {
        let rl = self.mono_loop();
        let mut paths: Vec<MonoPath> = Vec::new();
        let mut decisions: Vec<bool> = Vec::new();
        let mut ntypes = 0usize;
        self.temp_pool = Vec::new();
        let mut journal: Option<Vec<JournalEntry>>;
        loop {
            self.ir = Vec::new();
            self.decisions = decisions.clone();
            self.dpos = 0;
            self.new_points = Vec::new();
            self.temp_counter = 0;
            self.journal = Some(Vec::new());
            self.gen += 1;
            self.current_frame = Some(fr.clone());
            self.steps = 0;
            {
                let regs = fr.borrow().regs.clone();
                let mut r = regs.borrow_mut();
                r.reset();
                r.multi = multi_in.clone();
                r.known = known.clone();
                r.use_hints = !known.is_empty();
            }
            self.type_syms = Some(HashMap::new());
            self.type_guesses = guesses.clone();
            self.type_calls = 0;
            let mut env = match state_in {
                None => self.mono_make_env(fr, None)?,
                Some(st) => {
                    let mut values = st.clone();
                    let p =
                        pc.ok_or_else(|| MvError::Lift("mono unit with a state but no pc".into()))?;
                    values.insert(
                        var_id(&rl.pcvar),
                        Value::Num(Num::Int(Int128::from_i128(p as i128))),
                    );
                    self.mono_make_env(fr, Some(&values))?
                }
            };
            let from_fetch = state_in.is_some();
            let outcome = match self.mono_run(&rl, &mut env, from_fetch) {
                Ok(MonoRunEnd::Fetch) => self.mono_next_outcome(fr, &env, state_in, multi_in)?,
                Ok(MonoRunEnd::Ret(vals)) => self.mono_ret_outcome(&vals)?,
                Err(MvError::VmwIpe) => MonoOutcome::Crash,
                Err(MvError::EnvKeyed(_)) => {
                    let regs = fr.borrow().regs.clone();
                    let mut keys: Vec<i64> = regs.borrow().reads.keys().cloned().collect();
                    keys.sort();
                    self.mono_abort_unit()?;
                    return Err(MvError::KeyNeeded(keys));
                }
                Err(MvError::ErrorCall(v)) => {
                    let e = self.to_ir(&v)?;
                    MonoOutcome::Error(e)
                }
                Err(MvError::Unsupported(msg)) => {
                    if msg.contains("blow-up")
                        && !fr.borrow().regs.borrow().reads.is_empty()
                        && known.is_empty()
                        && mono_hashes_strings(&self.ir)
                    {
                        let regs = fr.borrow().regs.clone();
                        let mut keys: Vec<i64> = regs.borrow().reads.keys().cloned().collect();
                        keys.sort();
                        self.mono_abort_unit()?;
                        return Err(MvError::KeyNeeded(keys));
                    }
                    self.mono_abort_unit()?;
                    return Err(MvError::Lift(format!(
                        "{}pc {}: {}",
                        fr.borrow().prefix,
                        mono_pc_text(pc),
                        msg
                    )));
                }
                Err(MvError::Lua(v)) => {
                    self.mono_abort_unit()?;
                    return Err(MvError::Lift(format!(
                        "{}pc {}: {}",
                        fr.borrow().prefix,
                        mono_pc_text(pc),
                        display(&v)
                    )));
                }
                Err(e) => return Err(e),
            };
            ntypes = ntypes.max(self.type_calls);
            let mut ir: Vec<MonoIrItem> = Vec::new();
            for item in self.ir.drain(..) {
                match item {
                    IrItem::Stat(s) => ir.push(MonoIrItem::Stat(s)),
                    IrItem::Branch(c, d) => ir.push(MonoIrItem::Branch(c, d)),
                    IrItem::Snap(Some(s)) => ir.push(MonoIrItem::Stat(s)),
                    IrItem::Snap(None) => {}
                }
            }
            let outcome = match outcome {
                MonoOutcome::Next {
                    pc, state, multi, ..
                } => {
                    let stats: Vec<Node> = ir
                        .iter()
                        .filter_map(|x| match x {
                            MonoIrItem::Stat(s) => Some(s.clone()),
                            MonoIrItem::Branch(_, _) => None,
                        })
                        .collect();
                    let nk = self.mono_propagate_hints(fr, hints_in, &stats)?;
                    MonoOutcome::Next {
                        pc,
                        state,
                        multi,
                        nk,
                    }
                }
                other => other,
            };
            paths.push(MonoPath {
                decisions: self.decisions.clone(),
                ir,
                outcome,
            });
            journal = self.journal.take();
            let mut d = self.decisions.clone();
            while matches!(d.last(), Some(false)) {
                d.pop();
            }
            if d.is_empty() {
                break;
            }
            if let Some(j) = &journal {
                self.rollback(j)?;
            }
            let last = d.len() - 1;
            d[last] = false;
            decisions = d;
        }
        Ok((paths, journal, ntypes))
    }

    fn mono_run(&mut self, rl: &RunLoop, env: &mut Env, from_fetch: bool) -> Res<MonoRunEnd> {
        let mut i = if from_fetch {
            rl.fetch_idx
        } else {
            rl.entry_idx
        };
        let mut first = true;
        loop {
            if !first && rl.is_fetch[i] {
                return Ok(MonoRunEnd::Fetch);
            }
            first = false;
            let block = &rl.program[i];
            self.mono_exec_stats(&block.body, env)?;
            match &block.term {
                TermOp::Jump(j) => i = *j,
                TermOp::Cond(e, t, f) => {
                    let val = self.mono_eval_expr(e, env)?;
                    let d = if matches!(val, Value::Sym(_) | Value::SymMulti(_)) {
                        self.decide(&val)?
                    } else {
                        val.truthy()
                    };
                    i = if d { *t } else { *f };
                }
                TermOp::Ret(exprs) => {
                    let vals = self.mono_eval_exprlist(exprs, env)?;
                    return Ok(MonoRunEnd::Ret(vals));
                }
                TermOp::Exit => return Ok(MonoRunEnd::Ret(Vec::new())),
                TermOp::Invalid(id) => {
                    return Err(MvError::Lift(format!(
                        "run loop: block {} not in schedule",
                        id
                    )))
                }
            }
            if i == usize::MAX || i >= rl.program.len() {
                return Err(MvError::Lift("run loop: successor not in schedule".into()));
            }
            self.steps += 1;
            if self.steps > self.max_steps {
                return Err(MvError::Unsupported("step limit exceeded".into()));
            }
        }
    }

    pub fn mono_exec_stats(&mut self, stats: &[StmtOp], env: &mut Env) -> Res<()> {
        for s in stats {
            self.mono_exec_stat(s, env)?;
        }
        Ok(())
    }

    fn mono_exec_stat(&mut self, s: &StmtOp, env: &mut Env) -> Res<()> {
        match s {
            StmtOp::AssignLocal { var, expr } => {
                let mut val = self.mono_eval_expr(expr, env)?;
                if let Value::SymMulti(m) = &val {
                    val = new_sym(SelectN(m.var.clone(), m.offset + 1));
                }
                mono_set_local(env, var, val);
                Ok(())
            }
            StmtOp::AssignGlobal { name, expr } => {
                let mut val = self.mono_eval_expr(expr, env)?;
                if let Value::SymMulti(m) = &val {
                    val = new_sym(SelectN(m.var.clone(), m.offset + 1));
                }
                self.mono_set_global(name, val);
                Ok(())
            }
            StmtOp::Assign { targets, exprs } => {
                let mut pre: Vec<Option<(Value, Value)>> = Vec::with_capacity(targets.len());
                for t in targets {
                    match t {
                        TargetOp::Index(o, k) => {
                            let ov = self.mono_eval_expr(o, env)?;
                            let kv = self.mono_eval_expr(k, env)?;
                            pre.push(Some((ov, kv)));
                        }
                        _ => pre.push(None),
                    }
                }
                let vals = self.mono_eval_exprlist(exprs, env)?;
                for i in (0..targets.len()).rev() {
                    let val = vals.get(i).cloned().unwrap_or(Value::Nil);
                    match &targets[i] {
                        TargetOp::Global(name) => self.mono_set_global(name, val),
                        TargetOp::Local(var) => mono_set_local(env, var, val),
                        TargetOp::Index(_, _) => {
                            let (o, k) = match &pre[i] {
                                Some(p) => p.clone(),
                                None => (Value::Nil, Value::Nil),
                            };
                            self.setindex(&o, &k, &val)?;
                        }
                    }
                }
                Ok(())
            }
            StmtOp::Local { vars, exprs } => {
                let vals = match exprs {
                    Some(list) => self.mono_eval_exprlist(list, env)?,
                    None => Vec::new(),
                };
                for (i, var) in vars.iter().enumerate() {
                    let val = vals.get(i).cloned().unwrap_or(Value::Nil);
                    env.vars.set(var_id(var), cell(val));
                }
                Ok(())
            }
            StmtOp::CallStat(call) => {
                self.mono_eval_call_op(call, env)?;
                Ok(())
            }
            StmtOp::Compound { target, op, expr } => match target {
                CompoundTarget::Name { read, assign } => {
                    let cur = self.mono_eval_expr(read, env)?;
                    let e = self.mono_eval_expr(expr, env)?;
                    let nv = self.binop(op, &cur, &e)?;
                    match assign {
                        TargetOp::Global(name) => self.mono_set_global(name, nv),
                        TargetOp::Local(var) => mono_set_local(env, var, nv),
                        TargetOp::Index(_, _) => {}
                    }
                    Ok(())
                }
                CompoundTarget::Index { obj, key } => {
                    let o = self.mono_eval_expr(obj, env)?;
                    let k = self.mono_eval_expr(key, env)?;
                    let cur = self.index(&o, &k)?;
                    let e = self.mono_eval_expr(expr, env)?;
                    let nv = self.binop(op, &cur, &e)?;
                    self.setindex(&o, &k, &nv)?;
                    Ok(())
                }
            },
            StmtOp::If {
                tests,
                blocks,
                orelse,
            } => {
                for (c, b) in tests.iter().zip(blocks.iter()) {
                    let cv = self.mono_eval_expr(c, env)?;
                    if self.decide(&cv)? {
                        self.mono_exec_stats(b, env)?;
                        return Ok(());
                    }
                }
                if let Some(o) = orelse {
                    self.mono_exec_stats(o, env)?;
                }
                Ok(())
            }
            StmtOp::While { cond, body } => {
                loop {
                    let cv = self.mono_eval_expr(cond, env)?;
                    if !self.decide(&cv)? {
                        break;
                    }
                    match self.mono_exec_stats(body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                    self.steps += 1;
                    if self.steps > self.max_steps {
                        return Err(MvError::Unsupported("step limit exceeded".into()));
                    }
                }
                Ok(())
            }
            StmtOp::Repeat { body, cond } => {
                loop {
                    match self.mono_exec_stats(body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                    let cv = self.mono_eval_expr(cond, env)?;
                    if self.decide(&cv)? {
                        break;
                    }
                    self.steps += 1;
                    if self.steps > self.max_steps {
                        return Err(MvError::Unsupported("step limit exceeded".into()));
                    }
                }
                Ok(())
            }
            StmtOp::NumFor {
                var,
                start,
                stop,
                step,
                body,
            } => {
                let a = self.mono_eval_expr(start, env)?;
                let b = self.mono_eval_expr(stop, env)?;
                let c = match step {
                    Some(e) => self.mono_eval_expr(e, env)?,
                    None => Value::Num(Num::Int(Int128::from_i128(1))),
                };
                let (mut i, bn, cn) = match (&a, &b, &c) {
                    (Value::Num(x), Value::Num(y), Value::Num(z)) => (*x, *y, *z),
                    _ => {
                        return Err(MvError::Unsupported(
                            "symbolic numeric for in runtime code".into(),
                        ))
                    }
                };
                loop {
                    let go = if num_gt0(cn) {
                        num_le(i, bn)
                    } else {
                        num_ge(i, bn)
                    };
                    if !go {
                        break;
                    }
                    if let Some(var) = var {
                        env.vars.set(var_id(var), cell(Value::Num(i)));
                    }
                    match self.mono_exec_stats(body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                    i = num_add(i, cn);
                    self.steps += 1;
                    if self.steps > self.max_steps {
                        return Err(MvError::Unsupported("step limit exceeded".into()));
                    }
                }
                Ok(())
            }
            StmtOp::GenFor { vars, exprs, body } => {
                let vals = self.mono_eval_exprlist(exprs, env)?;
                let f = vals[0].clone();
                let mut ctl = vals[2].clone();
                loop {
                    let rs = self.call(f.clone(), vec![vals[1].clone(), ctl.clone()])?;
                    let rs = expand_values(&rs, vars.len());
                    if rs[0].is_nil() {
                        break;
                    }
                    if is_sym(&rs[0]) {
                        return Err(MvError::Unsupported(
                            "symbolic generic for in runtime code".into(),
                        ));
                    }
                    ctl = rs[0].clone();
                    for (i, var) in vars.iter().enumerate() {
                        let val = rs.get(i).cloned().unwrap_or(Value::Nil);
                        env.vars.set(var_id(var), cell(val));
                    }
                    match self.mono_exec_stats(body, env) {
                        Ok(()) => {}
                        Err(MvError::BreakEx) => break,
                        Err(MvError::ContinueEx) => {}
                        Err(e) => return Err(e),
                    }
                }
                Ok(())
            }
            StmtOp::Do(body) => self.mono_exec_stats(body, env),
            StmtOp::Return(exprs) => {
                let vals = self.mono_eval_exprlist(exprs, env)?;
                Err(MvError::ReturnEx(vals))
            }
            StmtOp::BreakOp => Err(MvError::BreakEx),
            StmtOp::ContinueOp => Err(MvError::ContinueEx),
            StmtOp::LocalFunction { var, func } => {
                let c = cell(Value::Nil);
                if let Some(var) = var {
                    env.vars.set(var_id(var), c.clone());
                }
                cell_set(
                    &c,
                    Value::Closure(Rc::new(LClosure {
                        func: func.clone(),
                        env: env.vars.clone(),
                        varargs: None,
                        tag: None,
                    })),
                );
                Ok(())
            }
            StmtOp::FunctionStat { target, func } => {
                let clo = Value::Closure(Rc::new(LClosure {
                    func: func.clone(),
                    env: env.vars.clone(),
                    varargs: None,
                    tag: None,
                }));
                match target {
                    TargetOp::Global(name) => {
                        self.mono_set_global(name, clo);
                        Ok(())
                    }
                    TargetOp::Local(var) => {
                        mono_set_local(env, var, clo);
                        Ok(())
                    }
                    TargetOp::Index(obj, key) => {
                        let o = self.mono_eval_expr(obj, env)?;
                        let k = self.mono_eval_expr(key, env)?;
                        self.setindex(&o, &k, &clo)
                    }
                }
            }
            StmtOp::Comment => Ok(()),
            StmtOp::Raw(node) => self.exec_stat(node, env),
        }
    }

    fn mono_set_global(&mut self, name: &str, val: Value) {
        let g = self.globals.clone();
        if let Value::Table(g) = &g {
            g.borrow_mut().hash.set(PyKey::Str(Rc::from(name)), val);
        }
    }

    fn mono_eval_global(&mut self, name: &str, key: &PyKey) -> Res<Value> {
        let g = self.globals.clone();
        if let Value::Table(t) = &g {
            let fast = {
                let b = t.borrow();
                b.tag.is_none()
                    && b.escaped.is_none()
                    && b.meta.is_none()
                    && !self.index_hook_active
            };
            if fast {
                let v = match t.borrow().hash.get(key) {
                    Some(x) if !x.is_nil() => x.clone(),
                    _ => Value::Nil,
                };
                return Ok(v);
            }
        }
        self.index(&g, &Value::Str(Rc::from(name)))
    }

    fn mono_index_value(&mut self, o: Value, k: Value, pk: Option<PyKey>) -> Res<Value> {
        if let Value::RegFile(rf) = &o {
            if !self.index_hook_active {
                let kk = mono_norm_key(&k);
                let mut r = rf.borrow_mut();
                return r.get(self, &kk);
            }
        }
        if let Value::Table(t) = &o {
            let (tag_none, escaped_none) = {
                let b = t.borrow();
                (b.tag.is_none(), b.escaped.is_none())
            };
            if tag_none && escaped_none && !self.index_hook_active {
                if let Some(pk) = &pk {
                    let found = t.borrow().hash.get(pk).cloned();
                    if let Some(x) = found {
                        if !x.is_nil() {
                            return Ok(x);
                        }
                    }
                    let b = t.borrow();
                    if b.meta.is_none() && b.multi_tail.is_none() {
                        return Ok(Value::Nil);
                    }
                }
            }
        }
        self.index(&o, &k)
    }

    fn mono_call_value(&mut self, fn_: Value, args: Vec<Value>) -> Res<Vec<Value>> {
        if !self.call_hook_active {
            if let Value::Func(hf) = &fn_ {
                let b = hf.borrow();
                if b.kind == "builtin" {
                    self.steps += 1;
                    if self.steps > self.max_steps {
                        return Err(MvError::Unsupported("step limit exceeded".into()));
                    }
                    let impl_ = match &b.name {
                        Some(n) => self.builtins.get(n.as_str()).copied(),
                        None => self.builtins.get("").copied(),
                    };
                    drop(b);
                    let r = match impl_ {
                        Some(f) => f(self, args),
                        None => {
                            let name = hf.borrow().name.clone().unwrap_or_default();
                            Err(MvError::Unsupported(format!("builtin {}", name)))
                        }
                    };
                    return r;
                }
            }
        }
        self.call(fn_, args)
    }

    fn mono_eval_multi(&mut self, m: &MultiOp, env: &mut Env) -> Res<Vec<Value>> {
        match m {
            MultiOp::Vararg => Ok(env.varargs.clone()),
            MultiOp::Call(c) => self.mono_eval_call_op(c, env),
        }
    }

    fn mono_eval_call_op(&mut self, c: &CallOp, env: &mut Env) -> Res<Vec<Value>> {
        match c {
            CallOp::Call { func, args } => {
                let fn_ = self.mono_eval_expr(func, env)?;
                let a = self.mono_eval_exprlist(args, env)?;
                self.mono_call_value(fn_, a)
            }
            CallOp::Method {
                obj,
                name: _,
                key,
                args,
            } => {
                let o = self.mono_eval_expr(obj, env)?;
                let f = self.mono_index_value(o.clone(), py_key_value(key), Some(key.clone()))?;
                let rest = self.mono_eval_exprlist(args, env)?;
                let mut a = Vec::with_capacity(rest.len() + 1);
                a.push(o);
                a.extend(rest);
                self.mono_call_value(f, a)
            }
        }
    }

    fn mono_eval_exprlist(&mut self, list: &ExprListOp, env: &mut Env) -> Res<Vec<Value>> {
        let mut out: Vec<Value> = Vec::with_capacity(list.items.len() + 1);
        for e in &list.items {
            out.push(self.mono_eval_expr(e, env)?);
        }
        if let Some(tail) = &list.tail {
            let mut tail_vals = self.mono_eval_multi(tail, env)?;
            out.append(&mut tail_vals);
        }
        if let Some(want) = list.want {
            if list.tail.is_none()
                && out.len() == want
                && !out.iter().any(|v| matches!(v, Value::SymMulti(_)))
            {
                return Ok(out);
            }
            out = expand_values(&out, want);
        }
        Ok(out)
    }

    fn mono_eval_expr(&mut self, e: &ExprOp, env: &mut Env) -> Res<Value> {
        match e {
            ExprOp::Const(v) => Ok(v.clone()),
            ExprOp::Local { var, name } => match env.vars.get(&var_id(var)) {
                Some(c) => Ok(cell_get(c)),
                None => Err(MvError::Unsupported(format!("unbound variable {}", name))),
            },
            ExprOp::Global { name, key } => self.mono_eval_global(name, key),
            ExprOp::IndexConst { obj, key, key_pk } => {
                let o = self.mono_eval_expr(obj, env)?;
                self.mono_index_value(o, key.clone(), Some(key_pk.clone()))
            }
            ExprOp::Index { obj, key } => {
                let o = self.mono_eval_expr(obj, env)?;
                let k = self.mono_eval_expr(key, env)?;
                let pk = match &k {
                    Value::Num(Num::Int(_)) | Value::Str(_) => Some(PyKey::from_value(&k)),
                    _ => None,
                };
                self.mono_index_value(o, k, pk)
            }
            ExprOp::Call(c) => {
                let vals = self.mono_eval_call_op(c, env)?;
                Ok(first_value(&vals))
            }
            ExprOp::BinOp { op, left, right } => {
                let a = self.mono_eval_expr(left, env)?;
                let b = self.mono_eval_expr(right, env)?;
                match op {
                    BinOpKind::Add | BinOpKind::Sub | BinOpKind::Mul => {
                        if let (Value::Num(Num::Int(x)), Value::Num(Num::Int(y))) = (&a, &b) {
                            let r = match op {
                                BinOpKind::Add => x.checked_add(*y),
                                BinOpKind::Sub => x.checked_sub(*y),
                                _ => x.checked_mul(*y),
                            };
                            if let Some(r) = r {
                                if -9007199254740992i128 < r && r < 9007199254740992i128 {
                                    return Ok(Value::Num(Num::Int(r)));
                                }
                            }
                        }
                        self.binop(mono_binop_name(op), &a, &b)
                    }
                    BinOpKind::Eq | BinOpKind::Ne => {
                        let fast = match (&a, &b) {
                            (Value::Num(Num::Int(x)), Value::Num(Num::Int(y))) => Some(x == y),
                            (Value::Str(x), Value::Str(y)) => Some(x == y),
                            (Value::Bool(x), Value::Bool(y)) => Some(x == y),
                            _ => None,
                        };
                        if let Some(eq) = fast {
                            return Ok(Value::Bool(if matches!(op, BinOpKind::Eq) {
                                eq
                            } else {
                                !eq
                            }));
                        }
                        self.binop(mono_binop_name(op), &a, &b)
                    }
                    BinOpKind::Lt | BinOpKind::Le | BinOpKind::Gt | BinOpKind::Ge => {
                        if let (Value::Num(Num::Int(x)), Value::Num(Num::Int(y))) = (&a, &b) {
                            let r = match op {
                                BinOpKind::Lt => x < y,
                                BinOpKind::Le => x <= y,
                                BinOpKind::Gt => x > y,
                                _ => x >= y,
                            };
                            return Ok(Value::Bool(r));
                        }
                        self.binop(mono_binop_name(op), &a, &b)
                    }
                    BinOpKind::Other(s) => self.binop(s, &a, &b),
                }
            }
            ExprOp::And(left, right) => {
                let a = self.mono_eval_expr(left, env)?;
                if is_sym(&a) {
                    if self.decide(&a)? {
                        return self.mono_eval_expr(right, env);
                    }
                    return Ok(a);
                }
                if truthy(&a) {
                    self.mono_eval_expr(right, env)
                } else {
                    Ok(a)
                }
            }
            ExprOp::Or(left, right) => {
                let a = self.mono_eval_expr(left, env)?;
                if is_sym(&a) {
                    if self.decide(&a)? {
                        return Ok(a);
                    }
                    return self.mono_eval_expr(right, env);
                }
                if truthy(&a) {
                    Ok(a)
                } else {
                    self.mono_eval_expr(right, env)
                }
            }
            ExprOp::UnOp { op, operand } => {
                let a = self.mono_eval_expr(operand, env)?;
                match op {
                    UnOpKind::Not => {
                        if a.is_nil() || matches!(a, Value::Bool(false)) {
                            return Ok(Value::Bool(true));
                        }
                        if matches!(a, Value::Bool(true))
                            || matches!(a, Value::Num(_) | Value::Str(_) | Value::Table(_))
                        {
                            return Ok(Value::Bool(false));
                        }
                        self.unop("not", &a)
                    }
                    UnOpKind::Other(s) => self.unop(s, &a),
                }
            }
            ExprOp::Vararg => Ok(first_value(&env.varargs)),
            ExprOp::Closure(func) => Ok(Value::Closure(Rc::new(LClosure {
                func: func.clone(),
                env: env.vars.clone(),
                varargs: None,
                tag: None,
            }))),
            ExprOp::Table(fields) => self.mono_make_table(fields, env),
            ExprOp::IfExpr {
                conds,
                values,
                orelse,
            } => {
                for (c, v) in conds.iter().zip(values.iter()) {
                    let cv = self.mono_eval_expr(c, env)?;
                    if self.decide(&cv)? {
                        return self.mono_eval_expr(v, env);
                    }
                }
                self.mono_eval_expr(orelse, env)
            }
            ExprOp::Raw(node) => self.eval(node, env),
        }
    }

    fn mono_make_table(&mut self, fields: &[FieldOp], env: &mut Env) -> Res<Value> {
        let mut t = HTable::new(None, None);
        t.fresh = true;
        t.born = self.gen;
        let mut idx: i64 = 1;
        for field in fields {
            match field {
                FieldOp::Pos(v) => {
                    let x = self.mono_eval_expr(v, env)?;
                    if !x.is_nil() {
                        t.hash.set(PyKey::Int(idx as i128), x);
                    }
                    idx += 1;
                }
                FieldOp::PosMulti(m) => {
                    let vals = self.mono_eval_multi(m, env)?;
                    for x in vals {
                        if let Value::SymMulti(m) = &x {
                            t.multi_tail = Some(std::rc::Rc::new((idx, m.clone())));
                            break;
                        }
                        if !x.is_nil() {
                            t.hash.set(PyKey::Int(idx as i128), x);
                        }
                        idx += 1;
                    }
                }
                FieldOp::Named(pk, v) => {
                    let x = self.mono_eval_expr(v, env)?;
                    if !x.is_nil() {
                        t.hash.set(pk.clone(), x);
                    }
                }
                FieldOp::Expr(ko, v) => {
                    let kk = match ko {
                        Some(k) => self.mono_eval_expr(k, env)?,
                        None => Value::Nil,
                    };
                    let x = self.mono_eval_expr(v, env)?;
                    if !x.is_nil() {
                        t.hash.set(PyKey::from_value(&kk), x);
                    }
                }
            }
        }
        let rc = Rc::new(RefCell::new(t));
        crate::vm::value::track_rc(&rc);
        let has_rf = rc
            .borrow()
            .hash
            .values()
            .into_iter()
            .any(|v| matches!(v, Value::RegFile(_)));
        if has_rf {
            self.rf_tables.insert(oid(&Value::Table(rc.clone())));
            self.desc_keep.push(Value::Table(rc.clone()));
            self.note_desc_pub(&rc);
        }
        Ok(Value::Table(rc))
    }

    fn mono_exec_body(&mut self, stats: &[StmtOp], env: &mut Env) -> Res<()> {
        self.mono_exec_stats(stats, env)
    }

    fn mono_exec_cfg(&mut self, c: &CompiledCfg, env: &mut Env) -> Res<()> {
        let mut i = c.entry;
        loop {
            let block = &c.blocks[i];
            self.mono_exec_stats(&block.body, env)?;
            match &block.term {
                TermOp::Jump(j) => i = *j,
                TermOp::Cond(e, t, f) => {
                    let val = self.mono_eval_expr(e, env)?;
                    i = if self.decide(&val)? { *t } else { *f };
                }
                TermOp::Ret(exprs) => {
                    let vals = self.mono_eval_exprlist(exprs, env)?;
                    return Err(MvError::ReturnEx(vals));
                }
                TermOp::Exit => return Err(MvError::ReturnEx(Vec::new())),
                TermOp::Invalid(id) => {
                    return Err(MvError::Lift(format!(
                        "run loop: block {} not in schedule",
                        id
                    )))
                }
            }
            if i == usize::MAX || i >= c.blocks.len() {
                return Err(MvError::Lift("run loop: successor not in schedule".into()));
            }
            self.steps += 1;
            if self.steps > self.max_steps {
                return Err(MvError::Unsupported("step limit exceeded".into()));
            }
        }
    }

    fn mono_abort_unit(&mut self) -> Res<()> {
        if let Some(j) = self.journal.take() {
            self.rollback(&j)?;
        }
        self.current_frame = None;
        self.type_syms = None;
        self.type_guesses = None;
        Ok(())
    }

    fn mono_next_outcome(
        &mut self,
        fr: &FrameRef,
        env: &Env,
        state_in: &Option<MonoStateMap>,
        multi_in: &Option<(i64, Rc<SymMulti>)>,
    ) -> Res<MonoOutcome> {
        let rl = self.mono_loop();
        let pcv = env
            .vars
            .get(&var_id(&rl.pcvar))
            .map(cell_get)
            .unwrap_or(Value::Nil);
        let pc = match mono_int(&pcv) {
            Some(p) => p,
            None => {
                return Err(MvError::Lift(format!("symbolic next pc {}", display(&pcv))));
            }
        };
        let mut state: MonoStateMap = HashMap::new();
        for vv in &rl.state_vars {
            if let Some(c) = env.vars.get(&var_id(vv)) {
                state.insert(var_id(vv), cell_get(c));
            }
        }
        let multi = fr.borrow().regs.borrow().multi.clone();
        if state_in.is_none() {
            let fid = frame_ref_id(fr);
            let st = self.mono_mut();
            st.frames.entry(fid).or_default().init_state = state.clone();
            return Ok(MonoOutcome::Next {
                pc,
                state,
                multi,
                nk: HashMap::new(),
            });
        }
        let state_in = state_in.as_ref().unwrap();
        let sym: Vec<u64> = rl
            .state_vars
            .iter()
            .filter(|vv| {
                let id = var_id(vv);
                matches!(state.get(&id), Some(Value::Lin(_)) | Some(Value::Sym(_)))
                    || matches!(state_in.get(&id), Some(Value::Lin(_)) | Some(Value::Sym(_)))
            })
            .map(var_id)
            .collect();
        let mut state = state;
        let mut multi = multi;
        if !sym.is_empty() {
            let changed = sym
                .iter()
                .any(|id| !mono_same_identity(state.get(id), state_in.get(id)));
            let produced = fr
                .borrow()
                .regs
                .borrow()
                .written
                .iter()
                .any(|w| matches!(w, WriteEntry::Multi(_)))
                || changed;
            if !produced {
                let consumed = fr.borrow().regs.borrow().consumed;
                let pending = multi_in.is_some() && mono_multi_same(&multi, multi_in) && !consumed;
                if !pending {
                    let fid = frame_ref_id(fr);
                    let init = self
                        .mono_mut()
                        .frames
                        .get(&fid)
                        .map(|f| f.init_state.clone())
                        .unwrap_or_default();
                    for id in &sym {
                        let val = init.get(id).cloned().unwrap_or(Value::Nil);
                        state.insert(*id, val);
                    }
                    multi = None;
                }
            }
        }
        Ok(MonoOutcome::Next {
            pc,
            state,
            multi,
            nk: HashMap::new(),
        })
    }

    fn mono_ret_outcome(&mut self, vals: &[Value]) -> Res<MonoOutcome> {
        let mut exprs: Vec<Node> = Vec::new();
        let n = vals.len();
        for (i, vv) in vals.iter().enumerate() {
            if let Value::SymMulti(m) = vv {
                if i == n - 1 {
                    exprs.push(multi_expr(m));
                    continue;
                }
            }
            exprs.push(self.to_ir(vv)?);
        }
        Ok(MonoOutcome::Ret(exprs))
    }

    fn mono_propagate_hints(
        &mut self,
        fr: &FrameRef,
        known: &HashMap<i64, Value>,
        ir: &[Node],
    ) -> Res<HashMap<i64, Value>> {
        let mut nk = known.clone();
        let regs = fr.borrow().regs.clone();
        let regvars: HashMap<u64, i64> = regs
            .borrow()
            .vars
            .iter()
            .map(|(k, vv)| (var_id(vv), *k))
            .collect();
        let mut temps: HashMap<u64, Option<Value>> = HashMap::new();
        let mut multis: HashMap<u64, Vec<Value>> = HashMap::new();
        for st in ir {
            let k = st.k();
            match &*k {
                Kind::MultiAssign { var, expr } => {
                    if let Kind::Call { func, args } = &*expr.k() {
                        if args.is_empty() {
                            if let Kind::Name { var: Some(fv), .. } = &*func.k() {
                                let kk = regvars.get(&var_id(fv)).copied();
                                let h = match kk {
                                    Some(k2) => nk.get(&k2).cloned(),
                                    None => temps.get(&var_id(fv)).cloned().flatten(),
                                };
                                if let Some(Value::ClosureHint(key)) = h {
                                    if let Some(vals) = self.mono_const_return(&key)? {
                                        multis.insert(var_id(var), vals);
                                    }
                                }
                            }
                        }
                    }
                    continue;
                }
                Kind::Assign { targets, exprs } => {
                    if targets.len() != 1 || exprs.len() != 1 {
                        continue;
                    }
                    let var = match &*targets[0].k() {
                        Kind::Name { var: Some(vv), .. } => vv.clone(),
                        _ => continue,
                    };
                    let res = self.mono_value_of_hint(&regvars, &nk, &temps, &multis, &exprs[0]);
                    let (ok, val) = match res {
                        Ok(vv) => {
                            let good = is_plain(&vv) || matches!(vv, Value::ClosureHint(_));
                            (good, vv)
                        }
                        Err(_) => (false, Value::Nil),
                    };
                    let kk = regvars.get(&var_id(&var)).copied();
                    let in_frame = var
                        .borrow()
                        .frame
                        .as_ref()
                        .map(|f| Rc::ptr_eq(f, fr))
                        .unwrap_or(false);
                    if kk.is_some() && in_frame {
                        let kk = kk.unwrap();
                        if ok {
                            nk.insert(kk, val);
                        } else {
                            nk.remove(&kk);
                        }
                    } else if ok {
                        temps.insert(var_id(&var), Some(val));
                    } else {
                        temps.remove(&var_id(&var));
                    }
                }
                _ => {}
            }
        }
        Ok(nk)
    }

    #[allow(clippy::too_many_arguments)]
    fn mono_value_of_hint(
        &mut self,
        regvars: &HashMap<u64, i64>,
        nk: &HashMap<i64, Value>,
        temps: &HashMap<u64, Option<Value>>,
        multis: &HashMap<u64, Vec<Value>>,
        e: &Node,
    ) -> Res<Value> {
        match &*e.k() {
            Kind::ClosureExpr(c) => {
                let key = c.proto.clone().unwrap_or_else(|| Key::Str("<none>".into()));
                return Ok(Value::ClosureHint(std::rc::Rc::new(key)));
            }
            Kind::SelectN { var, index } => {
                if let Some(vals) = multis.get(&var_id(var)) {
                    if *index >= 1 {
                        return Ok(vals
                            .get((*index - 1) as usize)
                            .cloned()
                            .unwrap_or(Value::Nil));
                    }
                    return Ok(Value::Nil);
                }
            }
            Kind::Name { var: Some(vv), .. } => {
                if let Some(k) = regvars.get(&var_id(vv)) {
                    if let Some(x) = nk.get(k) {
                        if matches!(x, Value::ClosureHint(_)) {
                            return Ok(x.clone());
                        }
                    }
                }
            }
            _ => {}
        }
        let mut lookup = |n: &Node| -> Res<Value> {
            if let Kind::Name { var: Some(vv), .. } = &*n.k() {
                if let Some(x) = temps.get(&var_id(vv)) {
                    return Ok(x.clone().unwrap_or(Value::Nil));
                }
                if let Some(k) = regvars.get(&var_id(vv)) {
                    if let Some(x) = nk.get(k) {
                        if is_plain(x) {
                            return Ok(x.clone());
                        }
                    }
                }
            }
            Err(MvError::NotConst)
        };
        const_eval(e, &mut lookup)
    }

    fn mono_const_return(&mut self, key: &Key) -> Res<Option<Vec<Value>>> {
        if let Some(v) = self.constret.get(key) {
            return Ok(v.clone());
        }
        self.constret.insert(key.clone(), None);
        let kid = match key {
            Key::Id(i) => *i,
            _ => return Ok(None),
        };
        let clo = match self.closure_objs.get(&kid) {
            Some(c) => c.clone(),
            None => return Ok(None),
        };
        let mut fr = self.frame_of.get(&kid).cloned();
        if fr.is_none() {
            let saved = CapturedState::capture(self);
            let r = self.mono_lift(clo);
            saved.restore(self);
            fr = r.ok();
        }
        let fr = match fr {
            Some(f) => f,
            None => return Ok(None),
        };
        let cfg = match fr.borrow().cfg.clone() {
            Some(c) => c,
            None => return Ok(None),
        };
        let vals = self.mono_eval_const_cfg(&cfg);
        self.constret.insert(key.clone(), vals.clone());
        Ok(vals)
    }

    fn mono_eval_const_cfg(&mut self, cfg: &CFG) -> Option<Vec<Value>> {
        let mut env: HashMap<u64, Value> = HashMap::new();
        let mut b = cfg.entry.clone();
        let mut steps = 0;
        while steps < 2000 {
            steps += 1;
            let stats = b.borrow().stats.clone();
            for st in stats {
                let k = st.k();
                match &*k {
                    Kind::Close { .. } => continue,
                    Kind::Assign { targets, exprs } => {
                        if targets.len() != 1 || exprs.len() != 1 {
                            return None;
                        }
                        let var = match &*targets[0].k() {
                            Kind::Name { var: Some(vv), .. } => vv.clone(),
                            _ => return None,
                        };
                        let mut err = false;
                        let mut val = Value::Nil;
                        {
                            let mut lookup = |n: &Node| -> Res<Value> {
                                if let Kind::Name { var: Some(vv), .. } = &*n.k() {
                                    if let Some(x) = env.get(&var_id(vv)) {
                                        return Ok(x.clone());
                                    }
                                }
                                Err(MvError::NotConst)
                            };
                            match const_eval(&exprs[0], &mut lookup) {
                                Ok(vv) => val = vv,
                                Err(_) => err = true,
                            }
                        }
                        if err {
                            return None;
                        }
                        env.insert(var_id(&var), val);
                    }
                    _ => return None,
                }
            }
            let term = b.borrow().term.clone();
            match term {
                Some(Term::Jump(n)) => b = n,
                Some(Term::Cond(c, x, y)) => {
                    let mut err = false;
                    let mut cv = Value::Nil;
                    {
                        let mut lookup = |n: &Node| -> Res<Value> {
                            if let Kind::Name { var: Some(vv), .. } = &*n.k() {
                                if let Some(val) = env.get(&var_id(vv)) {
                                    return Ok(val.clone());
                                }
                            }
                            Err(MvError::NotConst)
                        };
                        match const_eval(&c, &mut lookup) {
                            Ok(vv) => cv = vv,
                            Err(_) => err = true,
                        }
                    }
                    if err {
                        return None;
                    }
                    b = if cv.truthy() { x } else { y };
                }
                Some(Term::Ret(exprs)) => {
                    let mut out = Vec::new();
                    for e in exprs {
                        let mut err = false;
                        let mut val = Value::Nil;
                        {
                            let mut lookup = |n: &Node| -> Res<Value> {
                                if let Kind::Name { var: Some(vv), .. } = &*n.k() {
                                    if let Some(x) = env.get(&var_id(vv)) {
                                        return Ok(x.clone());
                                    }
                                }
                                Err(MvError::NotConst)
                            };
                            match const_eval(&e, &mut lookup) {
                                Ok(vv) => val = vv,
                                Err(_) => err = true,
                            }
                        }
                        if err {
                            return None;
                        }
                        out.push(val);
                    }
                    return Some(out);
                }
                _ => return Some(Vec::new()),
            }
        }
        None
    }

    fn mono_node_for(
        &mut self,
        fr: &FrameRef,
        ctx: &Rc<RefCell<MonoLiftCtx>>,
        pc: i64,
        state: &MonoStateMap,
        multi: &Option<(i64, Rc<SymMulti>)>,
        known: &HashMap<i64, Value>,
    ) -> Res<Block> {
        let rl = self.mono_loop();
        let code = state.get(&var_id(&rl.codevar)).cloned();
        let inst: Option<Value> = match &code {
            Some(Value::Table(t)) => hget(t, &Value::Num(Num::Int(Int128::from_i128(pc as i128)))),
            _ => None,
        };
        let relevant = rl.relevant_state(inst.as_ref());
        let key = MonoNodeKey::Pc(
            pc,
            relevant
                .iter()
                .map(|vv| (var_name(vv), mono_value_key(state.get(&var_id(vv)))))
                .collect(),
            multi_key(multi),
        );
        if let Some(Value::Table(t)) = &code {
            if inst.is_none() {
                if t.borrow().hash.is_empty() {
                    fr.borrow_mut().encrypted = true;
                }
                let mut c = ctx.borrow_mut();
                if let Some(b) = c.nodes.get(&MonoNodeKey::End) {
                    return Ok(b.clone());
                }
                let b = new_block(Vec::new());
                b.borrow_mut().term = Some(Term::Exit);
                c.nodes.insert(MonoNodeKey::End, b.clone());
                return Ok(b);
            }
        }
        {
            let mut c = ctx.borrow_mut();
            if let Some(b) = c.nodes.get(&key) {
                let b = b.clone();
                drop(c);
                let mut hh = self.hints.borrow_mut();
                if let Some(h) = hh.get_mut(&b.borrow().id) {
                    let ks: Vec<i64> = h.keys().cloned().collect();
                    for k in ks {
                        let keep = match known.get(&k) {
                            Some(nv) => same_hint(h.get(&k).unwrap(), nv),
                            None => false,
                        };
                        if !keep {
                            h.remove(&k);
                        }
                    }
                }
                return Ok(b);
            }
            let b = new_block(Vec::new());
            b.borrow_mut().tag = Some(format!("pc:{}", pc).into());
            c.nodes.insert(key, b.clone());
            self.hints.borrow_mut().insert(b.borrow().id, known.clone());
            c.work.push((b.clone(), pc, state.clone(), multi.clone()));
            Ok(b)
        }
    }

    fn mono_build_tree(
        &mut self,
        fr: &FrameRef,
        blk: &Block,
        paths: &[MonoPath],
        ctx: &Rc<RefCell<MonoLiftCtx>>,
    ) -> Res<()> {
        let mut filled: HashSet<u64> = HashSet::new();
        for path in paths {
            let mut cur = blk.clone();
            let mut seg: Vec<Node> = Vec::new();
            for item in &path.ir {
                match item {
                    MonoIrItem::Branch(cond, d) => {
                        let cond = fresh_copy(cond);
                        if !filled.contains(&cur.borrow().id) {
                            cur.borrow_mut().stats.extend(seg.drain(..));
                            filled.insert(cur.borrow().id);
                        }
                        seg.clear();
                        let term = cur.borrow().term.clone();
                        match term {
                            None => {
                                let tb = new_block(Vec::new());
                                let fb = new_block(Vec::new());
                                cur.borrow_mut().term =
                                    Some(Term::Cond(cond, tb.clone(), fb.clone()));
                                cur = if *d { tb } else { fb };
                            }
                            Some(Term::Cond(_, tb, fb)) => {
                                cur = if *d { tb } else { fb };
                            }
                            _ => {
                                return Err(MvError::Lift("inconsistent path tree".into()));
                            }
                        }
                    }
                    MonoIrItem::Stat(s) => seg.push(fresh_copy(s)),
                }
            }
            if !filled.contains(&cur.borrow().id) {
                cur.borrow_mut().stats.extend(seg.drain(..));
                filled.insert(cur.borrow().id);
            }
            if cur.borrow().term.is_none() {
                match &path.outcome {
                    MonoOutcome::Ret(exprs) => {
                        let exprs: Vec<Node> = exprs.iter().map(fresh_copy).collect();
                        cur.borrow_mut().term = Some(Term::Ret(exprs));
                    }
                    MonoOutcome::Exit => cur.borrow_mut().term = Some(Term::Exit),
                    MonoOutcome::Error(msg) => {
                        let call = CallStat(Call(Name("error", None), vec![fresh_copy(msg)]));
                        cur.borrow_mut().stats.push(call);
                        cur.borrow_mut().term = Some(Term::Exit);
                    }
                    MonoOutcome::Crash => {
                        cur.borrow_mut().stats.push(Return(vec![]));
                        cur.borrow_mut().term = Some(Term::Exit);
                    }
                    MonoOutcome::Next {
                        pc,
                        state,
                        multi,
                        nk,
                    } => {
                        let target = self.mono_node_for(fr, ctx, *pc, state, multi, nk)?;
                        cur.borrow_mut().term = Some(Term::Jump(target));
                    }
                }
            }
        }
        Ok(())
    }
}

pub fn mono_lift_all(eng: &mut Engine, loop_elem: i64) -> Res<FrameRef> {
    if loop_elem <= 0 {
        return Err(MvError::Lift(
            "mono_lift_all: invalid run loop element".into(),
        ));
    }
    let stack = match &eng.roots.stack {
        Value::Table(t) => t.clone(),
        _ => return Err(MvError::Lift("run loop called outside a VM closure".into())),
    };
    let mut keys: Vec<i128> = stack
        .borrow()
        .hash
        .keys()
        .into_iter()
        .filter_map(|k| match k {
            PyKey::Int(i) => Some(i),
            _ => None,
        })
        .collect();
    keys.sort();
    let mut frames: Vec<Value> = Vec::new();
    for k in &keys {
        frames.push(
            stack
                .borrow()
                .hash
                .get(&PyKey::Int(*k))
                .cloned()
                .unwrap_or(Value::Nil),
        );
    }
    if frames.is_empty() {
        return Err(MvError::Lift("run loop called outside a VM closure".into()));
    }
    let wrapper_fn = match frames.last().unwrap() {
        Value::Table(t) => t
            .borrow()
            .hash
            .get(&PyKey::Int(1))
            .cloned()
            .unwrap_or(Value::Nil),
        _ => Value::Nil,
    };
    if wrapper_fn.is_nil() {
        return Err(MvError::Lift("cannot identify the VM wrapper".into()));
    }
    eng.loop_fn = eng.roots.handler.clone();
    eng.loop_elem = loop_elem;
    eng.loop_args0 = eng.roots.args.clone();
    eng.handler_ids.clear();
    eng.htable = None;
    eng.wrapper_fn = Some(wrapper_fn.clone());
    eng.wrapper_elem = match &wrapper_fn {
        Value::Func(hf) => hf.borrow().elem,
        _ => None,
    };
    eng.closure_objs.clear();
    eng.native_objs.clear();
    eng.cff_objs.clear();
    eng.closure_parent.clear();
    eng.frame_of.clear();
    eng.frames.clear();
    eng.pending.clear();
    eng.keyed_closures.clear();
    eng.dead_frames.clear();
    eng.fox_keys.clear();
    eng.key_requests.clear();
    eng.standins.clear();
    eng.keyed_unit = false;
    eng.constret.clear();
    eng.inner_map.clear();
    eng.decode_swept.clear();
    eng.hints = Rc::new(RefCell::new(HashMap::new()));
    eng.protocol = None;
    eng.main_closure = None;
    eng.frame_counter = 0;
    eng.call_hook_active = false;
    eng.index_hook_active = false;
    eng.setup_active = false;
    eng.setup_captured = None;
    eng.key_probe_active = false;
    eng.closure_hook_active = true;
    eng.max_steps = eng.max_steps.max(UNIT_STEPS);
    let rl = Rc::new(RunLoop::new(eng, loop_elem)?);
    eng.mono_state = Some(Box::new(MonoState {
        hook: MonoHook::None,
        captured: None,
        loop_loop: rl,
        frames: HashMap::new(),
        keyed_handlers: HashSet::new(),
        standins: Vec::new(),
    }));
    let main = wrapper_fn.clone();
    eng.main_closure = Some(main.clone());
    eng.pending.push(main.clone());
    eng.mono_drain_pending()?;
    match eng.frame_of.get(&oid(&main)) {
        Some(f) => Ok(f.clone()),
        None => Err(MvError::Lift("cannot lift the VM wrapper".into())),
    }
}

pub fn mono_resume_keyed(eng: &mut Engine) -> Res<FrameRef> {
    let standins = std::mem::take(&mut eng.mono_mut().standins);
    eng.key_requests = Vec::new();
    for (fr, blk, args) in standins {
        blk.borrow_mut().stats = Vec::new();
        blk.borrow_mut().term = None;
        let ctx = {
            let fid = frame_ref_id(&fr);
            mono_state_ref(eng)
                .and_then(|s| s.frames.get(&fid))
                .and_then(|f| f.ctx.clone())
        };
        if let Some(ctx) = ctx {
            eng.hints = fr.borrow().hints.clone();
            eng.mono_lift_unit(&fr, &blk, args.pc, &args.state, &args.multi, &ctx)?;
            eng.mono_drain(&fr, &ctx)?;
        }
    }
    let encrypted: Vec<FrameRef> = eng
        .frames
        .iter()
        .filter(|f| f.borrow().encrypted)
        .cloned()
        .collect();
    for fr in encrypted {
        let clo = fr.borrow().closure.clone();
        eng.frames.retain(|f| !Rc::ptr_eq(f, &fr));
        eng.dead_frames.push(fr);
        eng.frame_of.remove(&oid(&clo));
        eng.mono_lift(clo)?;
    }
    eng.mono_drain_pending()?;
    let main = eng
        .main_closure
        .clone()
        .ok_or_else(|| MvError::Lift("no main closure".into()))?;
    match eng.frame_of.get(&oid(&main)) {
        Some(f) => Ok(f.clone()),
        None => Err(MvError::Lift("main closure frame missing".into())),
    }
}

// Coded by prostone
