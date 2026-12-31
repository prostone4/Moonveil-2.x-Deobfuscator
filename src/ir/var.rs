// leakd.fr

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::decompile::decomp::Func;
use crate::syntax::ast::{name_with, Node};
use crate::vm::engine::FrameData as Frame;

pub type FrameRef = Rc<RefCell<Frame>>;
pub type FuncRef = Rc<RefCell<Func>>;

#[derive(Clone, Default)]
pub struct VarInfo {
    pub func: Option<FuncRef>,
    pub captured: bool,
    pub orig: Option<Var>,
    pub discard: bool,
}

pub struct VarData {
    pub id: u64,
    pub name: Rc<str>,
    pub kind: Rc<str>,
    pub is_ir: bool,
    pub func: Option<Node>,
    pub reads: Box<Vec<Node>>,
    pub writes: Box<Vec<Node>>,
    pub captured: bool,
    pub decl: Option<Node>,
    pub frame: Option<FrameRef>,
    pub index: Option<i32>,
    pub info: Option<Box<VarInfo>>,
    pub expr: Option<Node>,
}

pub type Var = Rc<RefCell<VarData>>;

static SCOPE_IDS: AtomicU64 = AtomicU64::new(0);
static IR_IDS: AtomicU64 = AtomicU64::new(0);

pub fn scope_var(name: &str, kind: &str, func: Option<Node>) -> Var {
    let id = SCOPE_IDS.fetch_add(1, Ordering::Relaxed) + 1;
    Rc::new(RefCell::new(VarData {
        id,
        name: Rc::from(name),
        kind: Rc::from(kind),
        is_ir: false,
        func,
        reads: Box::new(Vec::new()),
        writes: Box::new(Vec::new()),
        captured: false,
        decl: None,
        frame: None,
        index: None,
        info: None,
        expr: None,
    }))
}

pub fn irvar(name: &str, kind: &str, frame: Option<FrameRef>, index: Option<i64>) -> Var {
    let id = IR_IDS.fetch_add(1, Ordering::Relaxed) + 1;
    Rc::new(RefCell::new(VarData {
        id,
        name: Rc::from(name),
        kind: Rc::from(kind),
        is_ir: true,
        func: None,
        reads: Box::new(Vec::new()),
        writes: Box::new(Vec::new()),
        captured: false,
        decl: None,
        frame,
        index: index.map(|v| v as i32),
        info: None,
        expr: None,
    }))
}

pub fn mkvar(name: &str, kind: &str) -> Var {
    irvar(name, kind, None, None)
}

pub fn v(var: &Var) -> Node {
    let d = var.borrow();
    name_with(&d.name, Some(var.clone()))
}

pub fn var_name(v: &Var) -> String {
    v.borrow().name.to_string()
}

pub fn var_id(v: &Var) -> u64 {
    v.borrow().id
}

pub fn same_var(a: &Var, b: &Var) -> bool {
    Rc::ptr_eq(a, b)
}

pub fn is_ir(v: &Var) -> bool {
    v.borrow().is_ir
}

// leakd.fr - by prostone
