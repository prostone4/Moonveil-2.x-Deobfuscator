// prostone - leakd.fr

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::decompile::decomp::{func_pvars, function_with_pvars};
use crate::decompile::decomp_util::{rewrite_block, stat_defs, stat_exprs};
use crate::ir::cfg::{Block, BlockData, Term, CFG};
use crate::ir::var::{irvar, mkvar, same_var, v, var_id, var_name, FrameRef, Var};
use crate::loading::loader::Sample;
use crate::syntax::ast::*;
use crate::vm::engine::{FrameData, RegFile};
use crate::vm::luaeval::is_num;
use crate::vm::value::{cell_get, HTable, PyKey, Value};

pub struct CFFFrame {
    pub n: u64,
    pub prefix: String,
    pub func: Node,
    pub args_var: Var,
    pub numparams: usize,
    pub is_vararg: bool,
    pub vars: HashMap<u64, Var>,
    pub cfg: Option<CFG>,
    pub key: Option<u64>,
    pub data: FrameRef,
}

impl CFFFrame {
    pub fn var(&mut self, src: &Var) -> Var {
        let id = var_id(src);
        if let Some(r) = self.vars.get(&id) {
            return r.clone();
        }
        let name = format!("{}{}", self.prefix, var_name(src));
        let r = irvar(&name, "reg", Some(self.data.clone()), None);
        self.vars.insert(id, r.clone());
        r
    }
}

pub type CFFFrameRef = Rc<RefCell<CFFFrame>>;

static CFF_FRAME_N: AtomicU64 = AtomicU64::new(0);
static CFF_KEY_N: AtomicU64 = AtomicU64::new(0);
static PT_N: AtomicU64 = AtomicU64::new(0);

const CFF_KEY_BASE: u64 = 1 << 48;

fn next_pt() -> u64 {
    PT_N.fetch_add(1, Ordering::Relaxed) + 1
}

fn new_frame(func: &Node, key: Option<u64>) -> CFFFrameRef {
    let n = CFF_FRAME_N.fetch_add(1, Ordering::Relaxed) + 1;
    let prefix = format!("C{}_", n);
    let (numparams, is_vararg) = match &*func.k() {
        Kind::Function(f) => (f.params.len(), f.is_vararg),
        _ => (0, false),
    };
    let data: FrameRef = Rc::new(RefCell::new(FrameData {
        n: 1_000_000_000 + n,
        prefix: prefix.clone(),
        closure: Value::Nil,
        regs: Rc::new(RefCell::new(RegFile::new())),
        args_var: irvar("C_ARGS", "args", None, None),
        ctx: Value::Nil,
        loop_args: Vec::new(),
        entry_ir: Vec::new(),
        cfg: None,
        numparams,
        uses_varargs: false,
        unit_temp_pools: HashMap::new(),
        new_vm: false,
        regs_pos: 0,
        encrypted: false,
        hints: Rc::new(RefCell::new(HashMap::new())),
        node_for_ctx: None,
    }));
    let args_var = irvar(&format!("{}ARGS", prefix), "args", Some(data.clone()), None);
    data.borrow_mut().args_var = args_var.clone();
    Rc::new(RefCell::new(CFFFrame {
        n,
        prefix,
        func: func.clone(),
        args_var,
        numparams,
        is_vararg,
        vars: HashMap::new(),
        cfg: None,
        key,
        data,
    }))
}

fn hget(t: &Rc<RefCell<HTable>>, k: &Value) -> Option<Value> {
    t.borrow().hash.get(&PyKey::from_value(k)).cloned()
}

fn norm_key(vv: &Value) -> Option<i64> {
    match vv {
        Value::Num(Num::Int(i)) => Some((*i).to_i128() as i64),
        Value::Num(Num::Float(f)) if f.fract() == 0.0 => Some(*f as i64),
        _ => None,
    }
}

pub struct RuntimeBoxes {
    pub boxes: Option<Value>,
    pub cache: HashMap<usize, Var>,
}

impl RuntimeBoxes {
    pub fn new(boxes: Option<Value>) -> RuntimeBoxes {
        RuntimeBoxes {
            boxes,
            cache: HashMap::new(),
        }
    }

    pub fn len(&self) -> usize {
        match &self.boxes {
            Some(Value::Table(t)) => t.borrow().hash.len(),
            _ => 0,
        }
    }

    pub fn get(&mut self, i: usize) -> Res<Var> {
        if let Some(vv) = self.cache.get(&i) {
            return Ok(vv.clone());
        }
        let t = match &self.boxes {
            Some(Value::Table(t)) => t.clone(),
            _ => return Err(MvError::CffIr("bad upvalue descriptor".into())),
        };
        let boxed = match hget(&t, &Value::Num(Num::Int(Int128::from_i128(i as i128)))) {
            Some(Value::Table(b)) => b,
            _ => return Err(MvError::CffIr("bad upvalue descriptor".into())),
        };
        let vv = runtime_box_var(&boxed)?;
        self.cache.insert(i, vv.clone());
        Ok(vv)
    }
}

pub fn runtime_box_var(boxed: &Rc<RefCell<HTable>>) -> Res<Var> {
    let mut cont: Option<Value> = None;
    let mut key: Option<Value> = None;
    let items: Vec<Value> = boxed.borrow().hash.values();
    for val in items {
        match &val {
            Value::RegFile(_) | Value::VarBox(_) => cont = Some(val),
            _ if is_num(&val) => key = Some(val),
            _ => {}
        }
    }
    let (cont, key) = match (cont, key) {
        (Some(c), Some(k)) => (c, k),
        _ => return Err(MvError::CffIr("bad upvalue box".into())),
    };
    match cont {
        Value::RegFile(r) => {
            let k = norm_key(&key).ok_or_else(|| MvError::CffIr("bad upvalue box".into()))?;
            Ok(r.borrow_mut().var(k))
        }
        Value::VarBox(b) => Ok(b.borrow().var.clone()),
        _ => Err(MvError::CffIr("bad upvalue box".into())),
    }
}

pub enum BoxVars {
    Vars(Vec<Var>),
    Runtime(RuntimeBoxes),
}

impl BoxVars {
    pub fn len(&self) -> usize {
        match self {
            BoxVars::Vars(vs) => vs.len(),
            BoxVars::Runtime(r) => r.len(),
        }
    }

    pub fn get(&mut self, i: usize) -> Res<Var> {
        match self {
            BoxVars::Vars(vs) => vs
                .get(i.saturating_sub(1))
                .cloned()
                .ok_or_else(|| MvError::CffIr("box index out of range".into())),
            BoxVars::Runtime(r) => r.get(i),
        }
    }
}

fn function_body(e: &Node) -> Option<Vec<Node>> {
    match &*e.k() {
        Kind::Function(f) => Some(f.body.clone()),
        _ => None,
    }
}

pub fn classify_helpers(sample: &Sample) -> HashMap<String, String> {
    let mut roles: HashMap<String, String> = HashMap::new();
    for (name, e) in sample.fields.iter() {
        if matches!(&*e.k(), Kind::Function(_)) {
            if let Kind::Function(f) = &*e.k() {
                if f.is_vararg && f.body.len() == 1 {
                    if let Kind::Return { exprs } = &*f.body[0].k() {
                        if exprs.len() == 1 {
                            if let Kind::Table(fields) = &*exprs[0].k() {
                                if fields.len() == 2 {
                                    roles.insert(name.clone(), "pack".into());
                                    continue;
                                }
                            }
                        }
                    }
                }
            }
            let has_iter = walk(e)
                .iter()
                .any(|n| matches!(&*n.k(), Kind::Str(s) if s.as_ref() == "__iter"));
            if has_iter {
                roles.insert(name.clone(), "iter".into());
                continue;
            }
            if let Kind::Function(f) = &*e.k() {
                if f.is_vararg && f.params.len() == 2 && is_setlist(e) {
                    roles.insert(name.clone(), "setlist".into());
                    continue;
                }
            }
        }
        if let Kind::Call { func, args } = &*e.k() {
            if args.is_empty() {
                if let Kind::Paren { expr } = &*func.k() {
                    if matches!(&*expr.k(), Kind::Function(_)) {
                        let src = walk(expr);
                        if src
                            .iter()
                            .any(|n| matches!(&*n.k(), Kind::Str(s) if s.as_ref() == "__iter"))
                        {
                            roles.insert(name.clone(), "iter".into());
                            continue;
                        }
                        let body = function_body(expr).unwrap_or_default();
                        let inner = body.last().cloned();
                        if let Some(inner) = inner {
                            if let Kind::Return { exprs } = &*inner.k() {
                                if !exprs.is_empty() {
                                    if let Kind::Function(f) = &*exprs[0].k() {
                                        if f.params.len() == 1 {
                                            roles.insert(name.clone(), "unpack".into());
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    roles
}

fn is_setlist(e: &Node) -> bool {
    let (t, k, body) = match &*e.k() {
        Kind::Function(f) => {
            let pv = f.pvars.clone().unwrap_or_default();
            if pv.len() < 2 {
                return false;
            }
            (pv[0].clone(), pv[1].clone(), f.body.clone())
        }
        _ => return false,
    };
    let nodes = walk_block(&body);
    let has_select = nodes.iter().any(|n| {
        matches!(&*n.k(), Kind::Call { func, .. }
            if matches!(&*func.k(), Kind::Name { name, .. } if &**name == "select"))
    });
    let mut stores = 0;
    let mut store_key_ok = false;
    for n in &nodes {
        if let Kind::Assign { targets, .. } = &*n.k() {
            if targets.len() == 1 {
                if let Kind::Index { obj, key } = &*targets[0].k() {
                    if let Kind::Name { var: Some(ov), .. } = &*obj.k() {
                        if same_var(ov, &t) {
                            stores += 1;
                            store_key_ok = walk(key).iter().any(|x| {
                                matches!(&*x.k(), Kind::Name { var: Some(kv), .. } if same_var(kv, &k))
                            });
                        }
                    }
                }
            }
        }
    }
    has_select && stores == 1 && store_key_ok
}

pub fn factory_inner(fac: Option<&Node>) -> Option<Node> {
    let fac = fac?;
    if let Kind::Function(f) = &*fac.k() {
        if f.body.len() == 1 {
            if let Kind::Return { exprs } = &*f.body[0].k() {
                if exprs.len() == 1 && matches!(&*exprs[0].k(), Kind::Function(_)) {
                    return Some(exprs[0].clone());
                }
            }
        }
    }
    None
}

fn num_eq(a: &Num, b: &Num) -> bool {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x == y,
        _ => a.as_f64() == b.as_f64(),
    }
}

pub fn same_ref(a: &Node, b: &Node) -> bool {
    match (&*a.k(), &*b.k()) {
        (Kind::Name { var: va, name: na }, Kind::Name { var: vb, name: nb }) => match (va, vb) {
            (Some(x), Some(y)) => same_var(x, y),
            (None, None) => na == nb,
            _ => false,
        },
        (Kind::Index { obj: oa, key: ka }, Kind::Index { obj: ob, key: kb }) => {
            same_ref(oa, ob) && same_ref(ka, kb)
        }
        (Kind::Number(x), Kind::Number(y)) => num_eq(&x.to_num(), &y.to_num()),
        (Kind::Str(x), Kind::Str(y)) => x == y,
        _ => false,
    }
}

fn names_in(e: &Node) -> HashSet<u64> {
    let mut out = HashSet::new();
    for n in walk(e) {
        if let Kind::Name { var: Some(vv), .. } = &*n.k() {
            out.insert(var_id(vv));
        }
    }
    out
}

fn has_call(e: &Node) -> bool {
    walk(e)
        .iter()
        .any(|n| matches!(&*n.k(), Kind::Call { .. } | Kind::Method { .. }))
}

pub fn sequentialise(targets: &[Node], exprs: &[Node]) -> Vec<Node> {
    if targets.len() <= 1 || targets.len() != exprs.len() {
        return vec![Assign(targets.to_vec(), exprs.to_vec())];
    }
    let all_names: Vec<Var> = targets
        .iter()
        .filter_map(|t| match &*t.k() {
            Kind::Name { var: Some(vv), .. } => Some(vv.clone()),
            _ => None,
        })
        .collect();
    if all_names.len() != targets.len() {
        return vec![Assign(targets.to_vec(), exprs.to_vec())];
    }
    let mut ids: Vec<u64> = all_names.iter().map(var_id).collect();
    ids.sort();
    ids.dedup();
    if ids.len() != all_names.len() {
        return vec![Assign(targets.to_vec(), exprs.to_vec())];
    }
    let mut simple = true;
    for j in 1..exprs.len() {
        let used = names_in(&exprs[j]);
        if all_names[..j].iter().any(|t| used.contains(&var_id(t))) || has_call(&exprs[j]) {
            simple = false;
            break;
        }
    }
    if simple {
        return targets
            .iter()
            .zip(exprs.iter())
            .map(|(t, e)| Assign(vec![t.clone()], vec![e.clone()]))
            .collect();
    }
    let mut out: Vec<Node> = Vec::new();
    let mut temps: Vec<Node> = Vec::new();
    for e in exprs {
        if matches!(
            &*e.k(),
            Kind::Number(_) | Kind::Str(_) | Kind::Nil | Kind::TrueE | Kind::FalseE
        ) {
            temps.push(e.clone());
            continue;
        }
        let t = mkvar(&format!("pt{}", next_pt()), "tmp");
        out.push(Assign(vec![v(&t)], vec![e.clone()]));
        temps.push(v(&t));
    }
    for (tg, tv) in targets.iter().zip(temps.iter()) {
        let val = match &*tv.k() {
            Kind::Name { name, var } => Name(name, var.clone()),
            _ => tv.clone(),
        };
        out.push(Assign(vec![tg.clone()], vec![val]));
    }
    out
}

// Made by prostone - leakd.fr

pub struct Converter<'a> {
    pub sample: &'a Sample,
    pub objvars: HashSet<u64>,
    pub roles: HashMap<String, String>,
    pub box_layout: Option<(i64, i64, i64)>,
    pub frames: Vec<CFFFrameRef>,
    pub children: Vec<(CFFFrameRef, Vec<(u64, CFFFrameRef)>)>,
    pub parent: Vec<(CFFFrameRef, CFFFrameRef)>,
    pub pending: Vec<(CFFFrameRef, Node, Node, Vec<Var>)>,
    pub keyn: u64,
    pub closure_boxes: HashMap<u64, Vec<Var>>,
    pub native_children: Vec<(u64, Node, CFFFrameRef)>,
    pub boxregs: HashMap<u64, Var>,
    pub writes: HashMap<u64, String>,
    cur: Option<CFFFrameRef>,
    cur_fac: Option<Node>,
    box_vars: BoxVars,
    boxparam: Option<Var>,
}

impl<'a> Converter<'a> {
    pub fn new(sample: &'a Sample) -> Converter<'a> {
        Converter {
            sample,
            objvars: HashSet::new(),
            roles: classify_helpers(sample),
            box_layout: None,
            frames: Vec::new(),
            children: Vec::new(),
            parent: Vec::new(),
            pending: Vec::new(),
            keyn: 0,
            closure_boxes: HashMap::new(),
            native_children: Vec::new(),
            boxregs: HashMap::new(),
            writes: HashMap::new(),
            cur: None,
            cur_fac: None,
            box_vars: BoxVars::Vars(Vec::new()),
            boxparam: None,
        }
    }

    pub fn run(&mut self) -> Res<CFFFrameRef> {
        let main_fac = match self.sample.fields.get(&self.sample.main_name) {
            Some(f) => f.clone(),
            None => return Err(MvError::CffIr("unexpected main factory shape".into())),
        };
        let inner = match factory_inner(Some(&main_fac)) {
            Some(i) => i,
            None => return Err(MvError::CffIr("unexpected main factory shape".into())),
        };
        let main = self.convert_function(&inner, Some(&main_fac), BoxVars::Vars(Vec::new()))?;
        self.drain()?;
        Ok(main)
    }

    pub fn drain(&mut self) -> Res<()> {
        while !self.pending.is_empty() {
            let (fr, fn_, fac, boxes) = self.pending.remove(0);
            self.convert_into(fr, &fn_, Some(&fac), BoxVars::Vars(boxes))?;
        }
        Ok(())
    }

    pub fn new_key(&mut self) -> u64 {
        let n = CFF_KEY_N.fetch_add(1, Ordering::Relaxed) + 1;
        self.keyn += 1;
        CFF_KEY_BASE + n
    }

    pub fn convert_function(
        &mut self,
        fn_: &Node,
        fac: Option<&Node>,
        box_vars: BoxVars,
    ) -> Res<CFFFrameRef> {
        let fr = new_frame(fn_, None);
        self.frames.push(fr.clone());
        self.convert_into(fr.clone(), fn_, fac, box_vars)?;
        Ok(fr)
    }

    pub fn convert_into(
        &mut self,
        fr: CFFFrameRef,
        fn_: &Node,
        fac: Option<&Node>,
        box_vars: BoxVars,
    ) -> Res<()> {
        self.cur = Some(fr.clone());
        self.cur_fac = fac.cloned();
        self.box_vars = box_vars;
        let fpvars = fac.map(func_pvars).unwrap_or_default();
        self.boxparam = fpvars.get(1).cloned();
        if let Some(p0) = fpvars.first() {
            self.objvars.insert(var_id(p0));
        }
        let mut cfg = match crate::flattening::cff::unflatten(fn_, None) {
            Ok(Some(c)) => c,
            Ok(None) => {
                crate::flattening::lower::lower(fn_).map_err(|e| MvError::CffIr(e.to_string()))?
            }
            Err(e) => return Err(MvError::CffIr(format!("cannot unflatten: {}", e))),
        };
        cfg.simplify();
        crate::ir::opt::optimize(&mut cfg, Some(fn_));
        cfg.simplify();
        self.boxregs.clear();
        self.writes.clear();
        let blocks = cfg.blocks();
        let mut newb: HashMap<u64, Block> = HashMap::new();
        for b in &blocks {
            newb.insert(b.borrow().id, BlockData::new(Vec::new()));
        }
        for b in &blocks {
            let nb = newb[&b.borrow().id].clone();
            let stats = self.convert_stats(&b.borrow().stats.clone())?;
            nb.borrow_mut().stats = stats;
            let term = b.borrow().term.clone();
            let nt = match &term {
                Some(Term::Jump(t)) => Some(Term::Jump(newb[&t.borrow().id].clone())),
                Some(Term::Cond(e, x, y)) => Some(Term::Cond(
                    self.expr(e)?,
                    newb[&x.borrow().id].clone(),
                    newb[&y.borrow().id].clone(),
                )),
                Some(Term::Ret(exprs)) => {
                    let mut ne = Vec::new();
                    for e in exprs {
                        ne.push(self.expr(e)?);
                    }
                    Some(Term::Ret(ne))
                }
                _ => Some(Term::Exit),
            };
            nb.borrow_mut().term = nt;
        }
        let entry = newb[&cfg.entry.borrow().id].clone();
        let mut pre: Vec<Node> = Vec::new();
        let fn_pvars = func_pvars(fn_);
        for (i, pv) in fn_pvars.iter().enumerate() {
            let var = fr.borrow_mut().var(pv);
            let args = fr.borrow().args_var.clone();
            pre.push(Assign(vec![v(&var)], vec![SelectN(args, i as i64 + 1)]));
        }
        let params: HashSet<u64> = fn_pvars
            .iter()
            .map(|pv| var_id(&fr.borrow_mut().var(pv)))
            .collect();
        let mut rest: Vec<u64> = self
            .boxregs
            .keys()
            .filter(|k| !params.contains(k))
            .copied()
            .collect();
        rest.sort();
        for vid in &rest {
            let var = self.boxregs[vid].clone();
            pre.push(Assign(vec![v(&var)], vec![Nil()]));
        }
        if !self.boxregs.is_empty() {
            self.close_dead_boxes(&blocks, &newb);
        }
        {
            let existing = entry.borrow().stats.clone();
            let mut stats = pre;
            stats.extend(existing);
            entry.borrow_mut().stats = stats;
        }
        fr.borrow_mut().cfg = Some(CFG::new(entry));
        Ok(())
    }

    fn children_add(&mut self, parent: &CFFFrameRef, key: u64, child: CFFFrameRef) {
        for (p, kids) in self.children.iter_mut() {
            if Rc::ptr_eq(p, parent) {
                kids.push((key, child));
                return;
            }
        }
        self.children.push((parent.clone(), vec![(key, child)]));
    }

    fn cur_var(&self, src: &Var) -> Var {
        let cur = self.cur.as_ref().expect("converter frame");
        cur.borrow_mut().var(src)
    }

    fn close_dead_boxes(&mut self, blocks: &[Block], newb: &HashMap<u64, Block>) {
        let regs: HashMap<u64, Var> = self.boxregs.clone();
        let caps: HashMap<u64, Vec<Var>> = self.closure_boxes.clone();
        let writes = self.writes.clone();
        let nbs: Vec<Block> = blocks
            .iter()
            .map(|b| newb[&b.borrow().id].clone())
            .collect();

        let used = |e: &Node, acc: &mut HashSet<u64>| {
            for n in walk(e) {
                match &*n.k() {
                    Kind::Name { var: Some(vv), .. } | Kind::MultiRef { var: vv } => {
                        let vid = var_id(vv);
                        if regs.contains_key(&vid) {
                            acc.insert(vid);
                        }
                    }
                    Kind::ClosureExpr(c) => {
                        if let Some(Key::Id(k)) = &c.proto {
                            if let Some(vs) = caps.get(k) {
                                for vv in vs {
                                    let vid = var_id(vv);
                                    if regs.contains_key(&vid) {
                                        acc.insert(vid);
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        };
        let detaching = |s: &Node| -> HashSet<u64> {
            let mut out = HashSet::new();
            match &*s.k() {
                Kind::MultiAssign { var, .. } => {
                    let vid = var_id(var);
                    if regs.contains_key(&vid) && writes.contains_key(&s.id) {
                        out.insert(vid);
                    }
                }
                Kind::Assign { targets, .. } => {
                    for tg in targets.iter() {
                        if let Kind::Name { var: Some(vv), .. } = &*tg.k() {
                            let vid = var_id(vv);
                            if regs.contains_key(&vid) && writes.contains_key(&tg.id) {
                                out.insert(vid);
                            }
                        }
                    }
                }
                _ => {}
            }
            out
        };
        let ref_stat = |s: &Node, acc: &mut HashSet<u64>| {
            for e in stat_exprs(s) {
                used(&e, acc);
            }
            let d = detaching(s);
            for vv in stat_defs(s) {
                let vid = var_id(&vv);
                if regs.contains_key(&vid) && !d.contains(&vid) {
                    acc.insert(vid);
                }
            }
        };

        let mut preds: HashMap<u64, Vec<Block>> = HashMap::new();
        for b in &nbs {
            preds.insert(b.borrow().id, Vec::new());
        }
        for b in &nbs {
            for x in b.borrow().succs() {
                preds.get_mut(&x.borrow().id).unwrap().push(b.clone());
            }
        }
        let mut gen: HashMap<u64, HashSet<u64>> = HashMap::new();
        let mut kill: HashMap<u64, HashSet<u64>> = HashMap::new();
        for b in &nbs {
            let id = b.borrow().id;
            let mut g: HashSet<u64> = HashSet::new();
            let mut kset: HashSet<u64> = HashSet::new();
            for e in crate::decompile::decomp_util::term_exprs(b) {
                used(&e, &mut g);
            }
            let stats = b.borrow().stats.clone();
            for s in stats.iter().rev() {
                let d = detaching(s);
                for x in &d {
                    g.remove(x);
                }
                for x in &d {
                    kset.insert(*x);
                }
                ref_stat(s, &mut g);
            }
            gen.insert(id, g);
            kill.insert(id, kset);
        }
        let mut live: HashMap<u64, HashSet<u64>> = nbs
            .iter()
            .map(|b| (b.borrow().id, HashSet::new()))
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for b in nbs.iter().rev() {
                let id = b.borrow().id;
                let mut out: HashSet<u64> = HashSet::new();
                for x in b.borrow().succs() {
                    out.extend(live[&x.borrow().id].iter().copied());
                }
                let mut inn = gen[&id].clone();
                for x in &out {
                    if !kill[&id].contains(x) {
                        inn.insert(*x);
                    }
                }
                if inn != live[&id] {
                    live.insert(id, inn);
                    changed = true;
                }
            }
        }

        let transfer = |s: &Node, cur: &mut HashSet<u64>| {
            for vid in detaching(s) {
                let mut is_box = false;
                if let Kind::Assign { targets, .. } = &*s.k() {
                    for tg in targets.iter() {
                        if let Kind::Name { var: Some(vv), .. } = &*tg.k() {
                            if var_id(vv) == vid
                                && writes.get(&tg.id).map(|w| w == "box").unwrap_or(false)
                            {
                                is_box = true;
                            }
                        }
                    }
                }
                if is_box {
                    cur.insert(vid);
                } else {
                    cur.remove(&vid);
                }
            }
        };
        let mut hold_in: HashMap<u64, HashSet<u64>> = nbs
            .iter()
            .map(|b| (b.borrow().id, HashSet::new()))
            .collect();
        let mut hold_out: HashMap<u64, HashSet<u64>> = hold_in.clone();
        let mut changed = true;
        while changed {
            changed = false;
            for b in &nbs {
                let id = b.borrow().id;
                let mut cur: HashSet<u64> = HashSet::new();
                for p in &preds[&id] {
                    cur.extend(hold_out[&p.borrow().id].iter().copied());
                }
                hold_in.insert(id, cur.clone());
                let stats = b.borrow().stats.clone();
                for s in &stats {
                    transfer(s, &mut cur);
                }
                if cur != hold_out[&id] {
                    hold_out.insert(id, cur);
                    changed = true;
                }
            }
        }
        let mut live_end: HashMap<u64, HashSet<u64>> = HashMap::new();
        for b in &nbs {
            let id = b.borrow().id;
            let mut e: HashSet<u64> = HashSet::new();
            for x in b.borrow().succs() {
                e.extend(live[&x.borrow().id].iter().copied());
            }
            for t in crate::decompile::decomp_util::term_exprs(b) {
                used(&t, &mut e);
            }
            live_end.insert(id, e);
        }
        for b in &nbs {
            let id = b.borrow().id;
            let mut cur: HashSet<u64> = hold_in[&id].clone();
            let stats = b.borrow().stats.clone();
            let mut after_live: Vec<HashSet<u64>> = vec![HashSet::new(); stats.len()];
            let mut lv: HashSet<u64> = live_end[&id].clone();
            for k in (0..stats.len()).rev() {
                after_live[k] = lv.clone();
                for d in detaching(&stats[k]) {
                    lv.remove(&d);
                }
                ref_stat(&stats[k], &mut lv);
            }
            let mut out: Vec<Node> = Vec::new();
            let mut edge: Vec<u64> = cur.difference(&lv).copied().collect();
            edge.retain(|vid| {
                preds[&id]
                    .iter()
                    .any(|p| live_end[&p.borrow().id].contains(vid))
            });
            edge.sort();
            for vid in &edge {
                out.push(Close(v(&regs[vid])));
            }
            for (k, s) in stats.iter().enumerate() {
                let before = cur.clone();
                let mut need: Vec<u64> = detaching(s).intersection(&cur).copied().collect();
                need.sort();
                let start = out.len();
                let is_assign = matches!(&*s.k(), Kind::Assign { .. });
                if !need.is_empty() && is_assign {
                    let mut after: Vec<Node> = Vec::new();
                    let targets = match &*s.k() {
                        Kind::Assign { targets, .. } => (**targets).clone(),
                        _ => Vec::new(),
                    };
                    let mut newtargets: Vec<Node> = Vec::new();
                    for tg in targets {
                        let mut detach_here = false;
                        let mut tg_name = String::new();
                        let mut tg_var: Option<Var> = None;
                        if let Kind::Name {
                            name,
                            var: Some(vv),
                        } = &*tg.k()
                        {
                            if need.contains(&var_id(vv)) {
                                detach_here = true;
                                tg_name = name.to_string();
                                tg_var = Some(vv.clone());
                            }
                        }
                        if detach_here {
                            let tmp = mkvar(&format!("pt{}", next_pt()), "tmp");
                            newtargets.push(v(&tmp));
                            if let Some(vv) = tg_var {
                                after.push(Close(Name(&tg_name, Some(vv))));
                            }
                            after.push(Assign(vec![tg.clone()], vec![v(&tmp)]));
                        } else {
                            newtargets.push(tg);
                        }
                    }
                    if let Kind::Assign { targets, .. } = &mut *s.km() {
                        *targets = Rc::new(newtargets);
                    }
                    out.push(s.clone());
                    out.extend(after);
                } else {
                    let reads_need = stat_exprs(s).iter().any(|e| {
                        walk(e).iter().any(|n| match &*n.k() {
                            Kind::Name { var: Some(vv), .. } | Kind::MultiRef { var: vv } => {
                                need.contains(&var_id(vv))
                            }
                            _ => false,
                        })
                    });
                    if !need.is_empty() && !reads_need {
                        for vid in &need {
                            out.push(Close(v(&regs[vid])));
                        }
                        out.push(s.clone());
                    } else {
                        out.push(s.clone());
                    }
                }
                for x in &out[start..] {
                    transfer(x, &mut cur);
                }
                let mut u: HashSet<u64> = HashSet::new();
                ref_stat(s, &mut u);
                let d = detaching(s);
                let mut dies: Vec<u64> = before
                    .intersection(&u)
                    .copied()
                    .filter(|vid| !after_live[k].contains(vid) && !d.contains(vid))
                    .collect();
                dies.sort();
                for vid in dies {
                    out.push(Close(v(&regs[&vid])));
                }
            }
            b.borrow_mut().stats = out;
        }
    }

    pub fn is_obj(&self, e: &Node) -> bool {
        matches!(&*e.k(), Kind::Name { var: Some(vv), .. } if self.objvars.contains(&var_id(vv)))
    }

    pub fn obj_field(&self, e: &Node) -> Option<String> {
        if let Kind::Index { obj, key } = &*e.k() {
            if self.is_obj(obj) {
                if let Kind::Str(s) = &*key.k() {
                    return Some(s.to_string());
                }
            }
        }
        None
    }

    pub fn box_ref(&mut self, e: &Node) -> Res<Option<Var>> {
        let (b1, n3, b2, n1) = {
            let k = e.k();
            let (obj, key) = match &*k {
                Kind::Index { obj, key } => (obj.clone(), key.clone()),
                _ => return Ok(None),
            };
            let (b1, k3) = match &*obj.k() {
                Kind::Index { obj, key } => (obj.clone(), key.clone()),
                _ => return Ok(None),
            };
            let (b2, k1) = match &*key.k() {
                Kind::Index { obj, key } => (obj.clone(), key.clone()),
                _ => return Ok(None),
            };
            let n3 = match &*k3.k() {
                Kind::Number(n) => n.to_num(),
                _ => return Ok(None),
            };
            let n1 = match &*k1.k() {
                Kind::Number(n) => n.to_num(),
                _ => return Ok(None),
            };
            (b1, n3, b2, n1)
        };
        if !same_ref(&b1, &b2) {
            return Ok(None);
        }
        if let Some(lay) = self.box_layout {
            if match_num_i64(&n1) != Some(lay.0) || match_num_i64(&n3) != Some(lay.2) {
                return Ok(None);
            }
        }
        self.box_target(&b1)
    }

    pub fn box_target(&mut self, b: &Node) -> Res<Option<Var>> {
        if let Kind::Name { var: Some(vv), .. } = &*b.k() {
            if !self.objvars.contains(&var_id(vv)) {
                if self
                    .boxparam
                    .as_ref()
                    .map(|p| same_var(p, vv))
                    .unwrap_or(false)
                {
                    return Ok(None);
                }
                let w = self.cur_var(vv);
                return Ok(Some(w));
            }
        }
        if let Kind::Index { obj, key } = &*b.k() {
            if let Kind::Name { var: Some(ov), .. } = &*obj.k() {
                let is_boxparam = self
                    .boxparam
                    .as_ref()
                    .map(|p| same_var(p, ov))
                    .unwrap_or(false);
                if is_boxparam {
                    if let Kind::Number(n) = &*key.k() {
                        if let Some(i) = match_num_i64(&n.to_num()) {
                            if i >= 1 && (i as usize) <= self.box_vars.len() {
                                return Ok(Some(self.box_vars.get(i as usize)?));
                            }
                            return Err(MvError::CffIr("box index out of range".into()));
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    pub fn box_ctor(&mut self, e: &Node) -> Option<Node> {
        let fields = match &*e.k() {
            Kind::Table(f) => f.clone(),
            _ => return None,
        };
        if fields.len() != 1 && fields.len() != 2 {
            return None;
        }
        if !fields.iter().all(|Field(kind, k, _)| {
            *kind == FieldKind::Expr && matches!(k, Some(x) if matches!(&*x.k(), Kind::Number(_)))
        }) {
            return None;
        }
        let idxf: Vec<(Num, Num)> = fields
            .iter()
            .filter_map(|Field(_, k, vv)| match (k, &*vv.k()) {
                (Some(x), Kind::Number(n)) => match &*x.k() {
                    Kind::Number(m) => Some((m.to_num(), n.to_num())),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        for (kn, vn) in idxf {
            let (k1, k2) = match (match_num_i64(&kn), match_num_i64(&vn)) {
                (Some(a), Some(b)) => (a, b),
                _ => continue,
            };
            if k1 == k2 {
                continue;
            }
            let mut val: Option<Node> = None;
            for Field(_, kk, vv) in &fields {
                if let Some(x) = kk {
                    if let Kind::Number(m) = &*x.k() {
                        if match_num_i64(&m.to_num()) == Some(k2) {
                            val = Some(vv.clone());
                        }
                    }
                }
            }
            if fields.len() == 2 && val.is_none() {
                continue;
            }
            let value = if fields.len() == 1 {
                Nil()
            } else {
                val.unwrap()
            };
            let rest: Vec<i64> = vec![1, 2, 3]
                .into_iter()
                .filter(|x| *x != k1 && *x != k2)
                .collect();
            if rest.len() != 1 {
                continue;
            }
            let k3 = rest[0];
            if self.box_layout.is_none() {
                self.box_layout = Some((k1, k2, k3));
            } else if self.box_layout != Some((k1, k2, k3)) {
                continue;
            }
            return Some(value);
        }
        None
    }

    pub fn is_self_box_assign(&self, tg: &Node, e: &Node) -> bool {
        let lay = match self.box_layout {
            Some(l) => l,
            None => return false,
        };
        if let Kind::Index { obj, key } = &*tg.k() {
            if let Kind::Number(n) = &*key.k() {
                if match_num_i64(&n.to_num()) == Some(lay.2) {
                    return same_ref(obj, e);
                }
            }
        }
        false
    }

    pub fn call_role(&self, e: &Node) -> Option<String> {
        let func = match &*e.k() {
            Kind::Call { func, .. } => func.clone(),
            _ => return None,
        };
        let fld = self.obj_field(&func)?;
        self.roles.get(&fld).cloned()
    }

    pub fn target(&mut self, tg: &Node) -> Res<Node> {
        let name_var = {
            let k = tg.k();
            match &*k {
                Kind::Name { name, var } => Some((name.clone(), var.clone())),
                _ => None,
            }
        };
        if let Some((name, var)) = name_var {
            match var {
                None => return Ok(Name(&name, None)),
                Some(vv) => {
                    if self.objvars.contains(&var_id(&vv)) {
                        return Err(MvError::CffIr("assignment to helper object".into()));
                    }
                    let n = v(&self.cur_var(&vv));
                    self.writes.insert(n.id, "plain".into());
                    return Ok(n);
                }
            }
        }
        if let Some(r) = self.box_ref(tg)? {
            return Ok(v(&r));
        }
        let (obj, key) = match &*tg.k() {
            Kind::Index { obj, key } => (obj.clone(), key.clone()),
            _ => return Err(MvError::CffIr("bad assignment target".into())),
        };
        if let Kind::Index { obj: o2, key: k2 } = &*obj.k() {
            if self.is_obj(o2) && matches!(&*k2.k(), Kind::Str(s) if s.as_ref() == "_") {
                let kk = self.expr(&key)?;
                if let Kind::Str(s) = &*kk.k() {
                    if is_ident(s) {
                        return Ok(Name(s, None));
                    }
                }
                return Ok(Index(Call(Name("getfenv", None), vec![]), kk));
            }
        }
        let o = self.expr(&obj)?;
        let kk = self.expr(&key)?;
        Ok(Index(o, kk))
    }

    pub fn expr(&mut self, e: &Node) -> Res<Node> {
        let k = e.k();
        match &*k {
            Kind::Name { name, var } => match var {
                None => Ok(Name(name, None)),
                Some(vv) => {
                    if self.objvars.contains(&var_id(vv)) {
                        return Err(MvError::CffIr("helper object used as a value".into()));
                    }
                    if self
                        .boxparam
                        .as_ref()
                        .map(|b| same_var(b, vv))
                        .unwrap_or(false)
                    {
                        return Err(MvError::CffIr("box list used as a value".into()));
                    }
                    Ok(v(&self.cur_var(vv)))
                }
            },
            Kind::Number(_)
            | Kind::Str(_)
            | Kind::Nil
            | Kind::TrueE
            | Kind::FalseE
            | Kind::Vararg => Ok(fresh_copy(e)),
            Kind::Index { obj, key } => {
                if let Some(r) = self.box_ref(e)? {
                    return Ok(v(&r));
                }
                if let Kind::Index { obj: o2, key: k2 } = &*obj.k() {
                    if self.is_obj(o2) && matches!(&*k2.k(), Kind::Str(s) if s.as_ref() == "_") {
                        let kk = self.expr(key)?;
                        if let Kind::Str(s) = &*kk.k() {
                            if is_ident(s) {
                                return Ok(Name(s, None));
                            }
                        }
                        return Ok(Index(Call(Name("getfenv", None), vec![]), kk));
                    }
                }
                if self.is_obj(obj) && matches!(&*key.k(), Kind::Str(s) if s.as_ref() == "_") {
                    return Ok(Call(Name("getfenv", None), vec![]));
                }
                let o = self.expr(obj)?;
                let kk = self.expr(key)?;
                Ok(Index(o, kk))
            }
            Kind::Call { func, args } => {
                if let Some(fld) = self.obj_field(func) {
                    let role = self.roles.get(&fld).cloned();
                    match role.as_deref() {
                        Some("unpack") => {
                            if let Some(a) = args.first() {
                                if let Kind::Name { var: Some(vv), .. } = &*a.k() {
                                    if !self.objvars.contains(&var_id(vv)) {
                                        return Ok(MultiRef(self.cur_var(vv)));
                                    }
                                }
                            }
                            return Err(MvError::CffIr("unpack of a non-variable".into()));
                        }
                        Some("iter") => {
                            let mut out = Vec::new();
                            for a in args.iter() {
                                out.push(self.expr(a)?);
                            }
                            if out.len() == 1 {
                                return Ok(out.pop().unwrap());
                            }
                            return Err(MvError::CffIr(
                                "iterator helper in expression context".into(),
                            ));
                        }
                        Some("pack") => {
                            return Err(MvError::CffIr("pack helper in expression context".into()))
                        }
                        _ => return Err(MvError::CffIr(format!("call of runtime helper {}", fld))),
                    }
                }
                let f = self.expr(func)?;
                let mut out = Vec::new();
                for a in args.iter() {
                    out.push(self.expr(a)?);
                }
                Ok(Call(f, out))
            }
            Kind::Method(d) => {
                let MethodData { obj, name, args } = &**d;
                if self.is_obj(obj) {
                    return self.closure(e);
                }
                let o = self.expr(obj)?;
                let mut out = Vec::new();
                for a in args {
                    out.push(self.expr(a)?);
                }
                Ok(Method(o, name, out))
            }
            Kind::BinOp { op, left, right } => {
                let l = self.expr(left)?;
                let r = self.expr(right)?;
                Ok(BinOp(op.as_str(), l, r))
            }
            Kind::UnOp { op, operand } => {
                let o = self.expr(operand)?;
                Ok(UnOp(op.as_str(), o))
            }
            Kind::Paren { expr } => {
                let x = self.expr(expr)?;
                Ok(Paren(x))
            }
            Kind::Table(fields) => {
                if let Some(vv) = self.box_ctor(e) {
                    return self.expr(&vv);
                }
                let mut out = Vec::new();
                for Field(kind, key, val) in fields {
                    let kk = if *kind == FieldKind::Expr {
                        match key {
                            Some(x) => Some(self.expr(x)?),
                            None => None,
                        }
                    } else {
                        key.clone()
                    };
                    let vv = self.expr(val)?;
                    out.push(Field(*kind, kk, vv));
                }
                Ok(Table(out))
            }
            Kind::Function(f) => {
                let body: Vec<Node> = f.body.iter().map(fresh_copy).collect();
                for n in walk_block(&body) {
                    if let Kind::Name { var: Some(vv), .. } = &*n.k() {
                        if self.objvars.contains(&var_id(vv))
                            || self
                                .boxparam
                                .as_ref()
                                .map(|b| same_var(b, vv))
                                .unwrap_or(false)
                        {
                            return Ok(Call(
                                Name("error", None),
                                vec![String("__MV_TAMPER_BRANCH inline function")],
                            ));
                        }
                    }
                }
                let key = self.new_key();
                let params = f.params.clone();
                let is_vararg = f.is_vararg;
                let pvars = f.pvars.clone().unwrap_or_default();
                let func = function_with_pvars(params, is_vararg, body, None, pvars);
                let cur = self.cur.clone().expect("converter frame");
                self.native_children.push((key, func, cur));
                Ok(ClosureExpr(Some(Key::Id(key)), None, None))
            }
            _ => Err(MvError::CffIr(format!(
                "unsupported expression {}",
                kind_name(&k)
            ))),
        }
    }

    fn closure(&mut self, m: &Node) -> Res<Node> {
        let (name, args) = match &*m.k() {
            Kind::Method(d) => (d.name.clone(), d.args.clone()),
            _ => return Err(MvError::CffIr("method expected".into())),
        };
        let fac = self.sample.fields.get(&name).cloned();
        let inner = match factory_inner(fac.as_ref()) {
            Some(i) => i,
            None => {
                return Ok(Call(
                    Name("error", None),
                    vec![String(&format!("__MV_TAMPER_BRANCH obj:{}", name))],
                ));
            }
        };
        let ibody = function_body(&inner).unwrap_or_default();
        if walk_block(&ibody)
            .iter()
            .any(|n| matches!(&*n.k(), Kind::NumFor(_) | Kind::GenFor(_)))
        {
            return self.native_closure(&name, &args, fac.as_ref(), &inner);
        }
        let mut boxes: Vec<Var> = Vec::new();
        if !args.is_empty() {
            if args.len() != 1 || !matches!(&*args[0].k(), Kind::Table(_)) {
                return Err(MvError::CffIr(
                    "unexpected closure factory arguments".into(),
                ));
            }
            let fields = match &*args[0].k() {
                Kind::Table(f) => f.clone(),
                _ => Vec::new(),
            };
            for Field(kind, _, val) in &fields {
                if *kind != FieldKind::Pos {
                    return Err(MvError::CffIr("unexpected box list".into()));
                }
                match self.box_target(val)? {
                    Some(bv) => boxes.push(bv),
                    None => return Err(MvError::CffIr("closure capture is not a box".into())),
                }
            }
        }
        let key = self.new_key();
        self.closure_boxes.insert(key, boxes.clone());
        let child = new_frame(&inner, Some(key));
        self.frames.push(child.clone());
        let cur = self.cur.clone().expect("converter frame");
        self.parent.push((child.clone(), cur.clone()));
        self.children_add(&cur, key, child.clone());
        let fac = fac.expect("closure factory");
        self.pending.push((child, inner, fac, boxes));
        Ok(ClosureExpr(Some(Key::Id(key)), None, None))
    }

    fn native_closure(
        &mut self,
        name: &str,
        args: &[Node],
        fac: Option<&Node>,
        inner: &Node,
    ) -> Res<Node> {
        let fpvars = fac.map(func_pvars).unwrap_or_default();
        let objvar = fpvars.first().cloned();
        let boxp = fpvars.get(1).cloned();
        let mut raw_boxes: Vec<Node> = Vec::new();
        if !args.is_empty() {
            if args.len() != 1 || !matches!(&*args[0].k(), Kind::Table(_)) {
                return Err(MvError::CffIr(
                    "unexpected closure factory arguments".into(),
                ));
            }
            let fields = match &*args[0].k() {
                Kind::Table(f) => f.clone(),
                _ => Vec::new(),
            };
            for Field(kind, _, val) in &fields {
                if *kind != FieldKind::Pos {
                    return Err(MvError::CffIr("unexpected box list".into()));
                }
                raw_boxes.push(val.clone());
            }
        }
        let mut err: Option<MvError> = None;
        let body: Vec<Node> = {
            let ib = function_body(inner).unwrap_or_default();
            ib.iter().map(fresh_copy).collect()
        };
        {
            let mut match_fn = |e: &Node| -> Option<Node> {
                if err.is_some() {
                    return None;
                }
                let idx = match descriptor_box_index(e, &boxp) {
                    Some(i) => i,
                    None => return None,
                };
                if idx < 1 || (idx as usize) > raw_boxes.len() {
                    err = Some(MvError::CffIr("native descriptor box out of range".into()));
                    return None;
                }
                let src = raw_boxes[(idx - 1) as usize].clone();
                match self.box_target(&src) {
                    Ok(Some(t)) => Some(v(&t)),
                    Ok(None) => {
                        err = Some(MvError::CffIr(
                            "native descriptor box is not a variable".into(),
                        ));
                        None
                    }
                    Err(e) => {
                        err = Some(e);
                        None
                    }
                }
            };
            for s in &body {
                for n in walk(s) {
                    match &mut *n.km() {
                        Kind::Assign { targets, .. } => {
                            let t = Rc::make_mut(targets);
                            for tg in t.iter_mut() {
                                if let Some(r) = match_fn(tg) {
                                    *tg = r;
                                }
                            }
                        }
                        Kind::CompoundAssign { target, .. } => {
                            let old = target.clone();
                            if let Some(r) = match_fn(&old) {
                                *target = r;
                            }
                        }
                        _ => {}
                    }
                }
            }
            rewrite_block(&body, &mut match_fn);
        }
        if let Some(e) = err {
            return Err(e);
        }
        for n in walk_block(&body) {
            if let Kind::Name { var: Some(vv), .. } = &*n.k() {
                if objvar.as_ref().map(|o| same_var(vv, o)).unwrap_or(false) {
                    return Ok(Call(
                        Name("error", None),
                        vec![String(&format!("__MV_TAMPER_BRANCH obj:{}", name))],
                    ));
                }
            }
        }
        let (params, is_vararg, pvars) = match &*inner.k() {
            Kind::Function(f) => (
                f.params.clone(),
                f.is_vararg,
                f.pvars.clone().unwrap_or_default(),
            ),
            _ => (Vec::new(), false, Vec::new()),
        };
        let func = function_with_pvars(params, is_vararg, body, None, pvars);
        let key = self.new_key();
        let cur = self.cur.clone().expect("converter frame");
        self.native_children.push((key, func, cur));
        Ok(ClosureExpr(Some(Key::Id(key)), None, None))
    }

    pub fn convert_stats(&mut self, stats: &[Node]) -> Res<Vec<Node>> {
        let mut out: Vec<Node> = Vec::new();
        for s in stats {
            let kind = s.k();
            match &*kind {
                Kind::Assign { targets, exprs } => {
                    let stargets = (**targets).clone();
                    let sexprs = (**exprs).clone();
                    let (targets, exprs): (Vec<Node>, Vec<Node>) = if sexprs.len() != stargets.len()
                    {
                        (stargets.clone(), sexprs.clone())
                    } else {
                        let mut t = Vec::new();
                        let mut e2 = Vec::new();
                        for i in 0..stargets.len() {
                            let ee = &sexprs[i];
                            if self.box_layout.is_none() {
                                self.box_ctor(ee);
                            }
                            if self.is_self_box_assign(&stargets[i], ee) {
                                continue;
                            }
                            t.push(stargets[i].clone());
                            e2.push(ee.clone());
                        }
                        (t, e2)
                    };
                    if targets.is_empty() {
                        continue;
                    }
                    let mut ntg: Vec<Node> = Vec::new();
                    for tg in &targets {
                        ntg.push(self.target(tg)?);
                    }
                    if exprs.len() == 1
                        && matches!(&*exprs[0].k(), Kind::Call { .. })
                        && self.call_role(&exprs[0]).as_deref() == Some("iter")
                    {
                        let cargs = match &*exprs[0].k() {
                            Kind::Call { args, .. } => args.as_ref().clone(),
                            _ => Vec::new(),
                        };
                        let mut args = Vec::new();
                        for a in &cargs {
                            args.push(self.expr(a)?);
                        }
                        let same = args.len() == ntg.len()
                            && args.iter().zip(ntg.iter()).all(|(a, t2)| {
                                match (&*a.k(), &*t2.k()) {
                                    (
                                        Kind::Name { var: Some(av), .. },
                                        Kind::Name { var: Some(tv), .. },
                                    ) => same_var(av, tv),
                                    _ => false,
                                }
                            });
                        if same {
                            continue;
                        }
                        out.push(Assign(ntg, args));
                        continue;
                    }
                    if ntg.len() > 1
                        && exprs.len() == ntg.len()
                        && exprs
                            .iter()
                            .any(|e| self.call_role(e).as_deref() == Some("pack"))
                    {
                        out.extend(self.split_with_pack(&ntg, &exprs)?);
                        continue;
                    }
                    if ntg.len() == 1
                        && exprs.len() == 1
                        && self.call_role(&exprs[0]).as_deref() == Some("pack")
                    {
                        let tvar = match &*ntg[0].k() {
                            Kind::Name { var: Some(vv), .. } => vv.clone(),
                            _ => return Err(MvError::CffIr("pack into non-variable".into())),
                        };
                        let cargs = match &*exprs[0].k() {
                            Kind::Call { args, .. } => args.as_ref().clone(),
                            _ => Vec::new(),
                        };
                        let mut args = Vec::new();
                        for a in &cargs {
                            args.push(self.expr(a)?);
                        }
                        let st = if args.len() == 1 {
                            MultiAssign(tvar, args[0].clone())
                        } else if args.is_empty() {
                            MultiAssign(tvar, Call(Name("unpack", None), vec![Table(Vec::new())]))
                        } else {
                            return Err(MvError::CffIr("pack of several expressions".into()));
                        };
                        self.writes.insert(st.id, "plain".into());
                        out.push(st);
                        continue;
                    }
                    let mut ne: Vec<Node> = Vec::new();
                    for e in &exprs {
                        ne.push(self.expr(e)?);
                    }
                    let mut boxed: Vec<usize> = Vec::new();
                    if exprs.len() == ntg.len() {
                        for (i, e) in exprs.iter().enumerate() {
                            let is_name = matches!(&*ntg[i].k(), Kind::Name { var: Some(_), .. });
                            if is_name && self.box_ctor(e).is_some() {
                                boxed.push(i);
                            }
                        }
                    }
                    for i in &boxed {
                        if let Kind::Name { var: Some(vv), .. } = &*ntg[*i].k() {
                            self.boxregs.insert(var_id(vv), vv.clone());
                            self.writes.insert(ntg[*i].id, "box".into());
                        }
                    }
                    out.extend(sequentialise(&ntg, &ne));
                }
                Kind::CallStat { call } => {
                    let call = call.clone();
                    if matches!(&*call.k(), Kind::Call { .. })
                        && self.call_role(&call).as_deref() == Some("setlist")
                    {
                        let cargs = match &*call.k() {
                            Kind::Call { args, .. } => args.as_ref().clone(),
                            _ => Vec::new(),
                        };
                        if cargs.len() >= 3 {
                            out.extend(self.setlist(&cargs)?);
                            continue;
                        }
                    }
                    let e = self.expr(&call)?;
                    out.push(CallStat(e));
                }
                Kind::Local(l) => {
                    let vars = l.vars.clone().unwrap_or_default();
                    let exprs = l.exprs.clone();
                    let mut tgs: Vec<Node> = Vec::new();
                    for vv in &vars {
                        let w = v(&self.cur_var(vv));
                        self.writes.insert(w.id, "plain".into());
                        tgs.push(w);
                    }
                    if !exprs.is_empty() {
                        let mut ne = Vec::new();
                        for e in &exprs {
                            ne.push(self.expr(e)?);
                        }
                        out.push(Assign(tgs, ne));
                    } else {
                        out.push(Assign(tgs, vars.iter().map(|_| Nil()).collect()));
                    }
                }
                Kind::CompoundAssign { op, target, expr } => {
                    let op = *op;
                    let target = target.clone();
                    let expr = expr.clone();
                    let tg = self.target(&target)?;
                    let lhs = match &*tg.k() {
                        Kind::Name { name, var } => Name(name, var.clone()),
                        _ => fresh_copy(&tg),
                    };
                    let rhs = self.expr(&expr)?;
                    out.push(Assign(vec![tg], vec![BinOp(op.as_str(), lhs, rhs)]));
                }
                _ => {
                    return Err(MvError::CffIr(format!(
                        "unsupported statement {} in flattened code",
                        kind_name(&kind)
                    )))
                }
            }
        }
        Ok(out)
    }

    pub fn setlist(&mut self, args: &[Node]) -> Res<Vec<Node>> {
        let tbl = self.expr(&args[0])?;
        let k = self.expr(&args[1])?;
        let vals = &args[2..];
        let mut out: Vec<Node> = Vec::new();
        for (i, v0) in vals.iter().enumerate() {
            let idx = if i == 0 {
                k.clone()
            } else {
                BinOp(
                    "+",
                    fresh_copy(&k),
                    Number(Num::Int(Int128::from_i128(i as i128))),
                )
            };
            let ve = self.expr(v0)?;
            let last = i + 1 == vals.len();
            if last
                && matches!(
                    &*ve.k(),
                    Kind::MultiRef { .. } | Kind::Call { .. } | Kind::Method { .. } | Kind::Vararg
                )
            {
                out.push(SetListMulti(fresh_copy(&tbl), idx, ve));
            } else {
                out.push(Assign(vec![Index(fresh_copy(&tbl), idx)], vec![ve]));
            }
        }
        Ok(out)
    }

    pub fn split_with_pack(&mut self, ntg: &[Node], exprs: &[Node]) -> Res<Vec<Node>> {
        let mut out: Vec<Node> = Vec::new();
        let mut pending: Vec<(Node, Var)> = Vec::new();
        let mut packvars: HashSet<u64> = HashSet::new();
        for (tg, e) in ntg.iter().zip(exprs.iter()) {
            if self.call_role(e).as_deref() == Some("pack") {
                let tvar = match &*tg.k() {
                    Kind::Name { var: Some(vv), .. } => vv.clone(),
                    _ => return Err(MvError::CffIr("unsupported pack assignment".into())),
                };
                let cargs = match &*e.k() {
                    Kind::Call { args, .. } => args.as_ref().clone(),
                    _ => Vec::new(),
                };
                if cargs.len() > 1 {
                    return Err(MvError::CffIr("unsupported pack assignment".into()));
                }
                let st = if cargs.len() == 1 {
                    MultiAssign(tvar.clone(), self.expr(&cargs[0])?)
                } else {
                    MultiAssign(
                        tvar.clone(),
                        Call(Name("unpack", None), vec![Table(Vec::new())]),
                    )
                };
                self.writes.insert(st.id, "plain".into());
                packvars.insert(var_id(&tvar));
                out.push(st);
            } else {
                let ce = self.expr(e)?;
                let read_early = walk(&ce).iter().any(|n| {
                    matches!(&*n.k(), Kind::Name { var: Some(vv), .. }
                        if packvars.contains(&var_id(vv)))
                });
                if read_early {
                    return Err(MvError::CffIr(
                        "pack target read in the same assignment".into(),
                    ));
                }
                let t = mkvar(&format!("pt{}", next_pt()), "tmp");
                out.push(Assign(vec![v(&t)], vec![ce]));
                pending.push((tg.clone(), t));
            }
        }
        for (tg, t) in pending {
            out.push(Assign(vec![tg], vec![v(&t)]));
        }
        Ok(out)
    }
}

fn match_num_i64(n: &Num) -> Option<i64> {
    match n {
        Num::Int(i) => Some((*i).to_i128() as i64),
        Num::Float(f) if f.fract() == 0.0 => Some(*f as i64),
        _ => None,
    }
}

fn descriptor_box_index(e: &Node, boxp: &Option<Var>) -> Option<i64> {
    let var_is = |nv: &Option<Var>| -> bool {
        match (nv, boxp) {
            (None, None) => true,
            (Some(a), Some(b)) => same_var(a, b),
            _ => false,
        }
    };
    let k = e.k();
    let (outer, outer_key) = match &*k {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    let (b1, k3) = match &*outer.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    let (b2, k1) = match &*outer_key.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    let (n1, ik1) = match &*b1.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    let (n2, ik2) = match &*b2.k() {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    let v1 = match &*n1.k() {
        Kind::Name { var, .. } => var.clone(),
        _ => return None,
    };
    let v2 = match &*n2.k() {
        Kind::Name { var, .. } => var.clone(),
        _ => return None,
    };
    if !var_is(&v1) || !var_is(&v2) {
        return None;
    }
    let i1 = match &*ik1.k() {
        Kind::Number(n) => match_num_i64(&n.to_num())?,
        _ => return None,
    };
    let i2 = match &*ik2.k() {
        Kind::Number(n) => match_num_i64(&n.to_num())?,
        _ => return None,
    };
    if i1 != i2 {
        return None;
    }
    if !matches!(&*k3.k(), Kind::Number(_)) || !matches!(&*k1.k(), Kind::Number(_)) {
        return None;
    }
    Some(i1)
}

pub fn convert_vm_element<'a>(
    sample: &'a Sample,
    clo: &Value,
    elem_index: i64,
) -> Res<(CFFFrameRef, Converter<'a>)> {
    let mut conv = Converter::new(sample);
    let el = match sample.elements.get((elem_index - 1).max(0) as usize) {
        Some(e) => e.clone(),
        None => return Err(MvError::CffIr(format!("missing element {}", elem_index))),
    };
    let pv = func_pvars(&el);
    let inner = match &*el.k() {
        Kind::Function(f) => match f.body.first() {
            Some(first) => match &*first.k() {
                Kind::Return { exprs } if !exprs.is_empty() => exprs[0].clone(),
                _ => return Err(MvError::CffIr("bad element".into())),
            },
            None => return Err(MvError::CffIr("bad element".into())),
        },
        _ => return Err(MvError::CffIr("bad element".into())),
    };
    let boxvar = pv.get(1).cloned();
    let mut boxes: Option<Value> = None;
    if let Some(bv) = &boxvar {
        if let Value::Closure(c) = clo {
            if let Some(cell) = c.env.get(&var_id(bv)) {
                boxes = Some(cell_get(cell));
            }
        }
    }
    let box_vars = match boxes {
        Some(b) => BoxVars::Runtime(RuntimeBoxes::new(Some(b))),
        None => BoxVars::Vars(Vec::new()),
    };
    let top = conv.convert_function(&inner, Some(&el), box_vars)?;
    conv.drain()?;
    Ok((top, conv))
}

// prostone @ leakd.fr
