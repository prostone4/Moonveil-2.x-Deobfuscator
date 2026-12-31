// LeakD | leakd.fr

use std::cell::{Ref, RefCell, RefMut};
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::common::py::{format_number, is_digit_char, Int128, Num};
use crate::ir::var::Var;

pub struct NodeData {
    pub id: u64,
    pub kind: RefCell<Kind>,
}

pub type Node = Rc<NodeData>;

static NODE_IDS: AtomicU64 = AtomicU64::new(0);

impl NodeData {
    pub fn k(&self) -> Ref<'_, Kind> {
        self.kind.borrow()
    }
    pub fn km(&self) -> RefMut<'_, Kind> {
        self.kind.borrow_mut()
    }
}

pub fn new_node(kind: Kind) -> Node {
    let id = NODE_IDS.fetch_add(1, Ordering::Relaxed) + 1;
    Rc::new(NodeData {
        id,
        kind: RefCell::new(kind),
    })
}

pub fn same(a: &Node, b: &Node) -> bool {
    Rc::ptr_eq(a, b)
}

pub fn node_str(n: &Node) -> Option<Rc<str>> {
    match &*n.k() {
        Kind::Str(s) => Some(s.clone()),
        _ => None,
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    Id(u64),
    Str(String),
    Num(i64),
    Tuple(Vec<Key>),
}

#[derive(Clone)]
pub struct FuncExpr {
    pub params: Vec<String>,
    pub is_vararg: bool,
    pub body: Vec<Node>,
    pub name: Option<String>,
    pub pvars: Option<Vec<Var>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FieldKind {
    Pos,
    Named,
    Expr,
}

#[derive(Clone)]
pub struct Field(pub FieldKind, pub Option<Node>, pub Node);

pub struct ClosureData {
    pub proto: Option<Key>,
    pub upvals: Option<Vec<Var>>,
    pub func: Option<Node>,
}

pub struct LocalStat {
    pub names: Vec<String>,
    pub exprs: Vec<Node>,
    pub attribs: Option<Vec<Option<String>>>,
    pub vars: Option<Vec<Var>>,
}

pub struct IfStat {
    pub tests: Vec<Node>,
    pub blocks: Vec<Vec<Node>>,
    pub orelse: Option<Vec<Node>>,
}

pub struct NumForStat {
    pub var: String,
    pub start: Node,
    pub stop: Node,
    pub step: Option<Node>,
    pub body: Vec<Node>,
    pub vars: Option<Vec<Var>>,
}

pub struct GenForStat {
    pub names: Vec<String>,
    pub exprs: Vec<Node>,
    pub body: Vec<Node>,
    pub vars: Option<Vec<Var>>,
}

pub struct LocalFunctionStat {
    pub name: String,
    pub func: Node,
    pub vars: Option<Vec<Var>>,
}

pub struct IfExprData {
    pub conds: Vec<Node>,
    pub values: Vec<Node>,
    pub orelse: Node,
}

pub struct MethodData {
    pub obj: Node,
    pub name: String,
    pub args: Vec<Node>,
}

#[derive(Clone)]
pub enum NumLit {
    Int(i64),
    Float(f64),
    Big(Rc<i128>),
}

impl NumLit {
    pub fn from_num(v: Num) -> NumLit {
        match v {
            Num::Int(i) => match i64::try_from(i) {
                Ok(x) => NumLit::Int(x),
                Err(_) => NumLit::Big(Rc::new((i).to_i128())),
            },
            Num::Float(f) => NumLit::Float(f),
        }
    }

    pub fn to_num(&self) -> Num {
        match self {
            NumLit::Int(i) => Num::Int(Int128::from_i128(*i as i128)),
            NumLit::Float(f) => Num::Float(*f),
            NumLit::Big(b) => Num::Int(Int128::from_i128(**b)),
        }
    }

    pub fn is_int(&self) -> bool {
        matches!(self, NumLit::Int(_) | NumLit::Big(_))
    }

    pub fn as_f64(&self) -> f64 {
        self.to_num().as_f64()
    }

    pub fn is_zero(&self) -> bool {
        self.to_num().is_zero()
    }

    pub fn as_i128(&self) -> Option<i128> {
        match self {
            NumLit::Int(i) => Some(*i as i128),
            NumLit::Big(b) => Some(**b),
            NumLit::Float(_) => None,
        }
    }

    pub fn as_float(&self) -> Option<f64> {
        match self {
            NumLit::Float(f) => Some(*f),
            _ => None,
        }
    }
}

#[allow(clippy::large_enum_variant)]
pub enum Kind {
    Nil,
    TrueE,
    FalseE,
    Number(NumLit),
    Str(Rc<str>),
    Vararg,
    Function(Box<FuncExpr>),
    Table(Vec<Field>),
    BinOp {
        op: Op,
        left: Node,
        right: Node,
    },
    UnOp {
        op: Op,
        operand: Node,
    },
    Name {
        name: Box<str>,
        var: Option<Var>,
    },
    Index {
        obj: Node,
        key: Node,
    },
    Call {
        func: Node,
        args: Box<Vec<Node>>,
    },
    Method(Box<MethodData>),
    Paren {
        expr: Node,
    },
    IfExpr(Box<IfExprData>),
    Local(Box<LocalStat>),
    Assign {
        targets: Rc<Vec<Node>>,
        exprs: Rc<Vec<Node>>,
    },
    CompoundAssign {
        op: Op,
        target: Node,
        expr: Node,
    },
    CallStat {
        call: Node,
    },
    Do {
        body: Vec<Node>,
    },
    While {
        cond: Node,
        body: Box<Vec<Node>>,
    },
    Repeat {
        body: Box<Vec<Node>>,
        cond: Node,
    },
    If(Box<IfStat>),
    NumFor(Box<NumForStat>),
    GenFor(Box<GenForStat>),
    FunctionStat {
        target: Node,
        func: Node,
        is_method: bool,
    },
    LocalFunction(Box<LocalFunctionStat>),
    Return {
        exprs: Vec<Node>,
    },
    Break,
    Continue,
    Goto {
        label: String,
    },
    Label {
        label: String,
    },
    Comment {
        text: String,
    },
    MultiRef {
        var: Var,
    },
    SelectN {
        var: Var,
        index: i64,
    },
    ClosureExpr(Box<ClosureData>),
    MultiAssign {
        var: Var,
        expr: Node,
    },
    SetListMulti {
        table: Node,
        index: Node,
        expr: Node,
    },
    Close {
        var: Node,
    },
}

#[allow(non_snake_case)]
pub fn Nil() -> Node {
    new_node(Kind::Nil)
}
#[allow(non_snake_case)]
pub fn TrueE() -> Node {
    new_node(Kind::TrueE)
}
#[allow(non_snake_case)]
pub fn FalseE() -> Node {
    new_node(Kind::FalseE)
}
#[allow(non_snake_case)]
pub fn Number(v: Num) -> Node {
    new_node(Kind::Number(NumLit::from_num(v)))
}
#[allow(non_snake_case)]
pub fn String(s: &str) -> Node {
    new_node(Kind::Str(Rc::from(s)))
}
#[allow(non_snake_case)]
pub fn Vararg() -> Node {
    new_node(Kind::Vararg)
}
#[allow(non_snake_case)]
pub fn Function(
    params: Vec<String>,
    is_vararg: bool,
    body: Vec<Node>,
    name: Option<String>,
) -> Node {
    new_node(Kind::Function(Box::new(FuncExpr {
        params,
        is_vararg,
        body,
        name,
        pvars: None,
    })))
}
#[allow(non_snake_case)]
pub fn Table(fields: Vec<Field>) -> Node {
    new_node(Kind::Table(fields))
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(u8)]
pub enum Op {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Concat,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Not,
    Len,
    IDiv,
    BAnd,
    BOr,
    BXor,
    Shl,
    Shr,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    ModAssign,
    PowAssign,
    ConcatAssign,
    BAndAssign,
    BOrAssign,
    ShlAssign,
    ShrAssign,
    IDivAssign,
    NeAlt,
    Bang,
    AndAnd,
    OrOr,
}

impl Op {
    pub fn as_str(self) -> &'static str {
        match self {
            Op::Add => "+",
            Op::Sub => "-",
            Op::Mul => "*",
            Op::Div => "/",
            Op::Mod => "%",
            Op::Pow => "^",
            Op::Concat => "..",
            Op::Eq => "==",
            Op::Ne => "~=",
            Op::Lt => "<",
            Op::Le => "<=",
            Op::Gt => ">",
            Op::Ge => ">=",
            Op::And => "and",
            Op::Or => "or",
            Op::Not => "not",
            Op::Len => "#",
            Op::IDiv => "//",
            Op::BAnd => "&",
            Op::BOr => "|",
            Op::BXor => "~",
            Op::Shl => "<<",
            Op::Shr => ">>",
            Op::AddAssign => "+=",
            Op::SubAssign => "-=",
            Op::MulAssign => "*=",
            Op::DivAssign => "/=",
            Op::ModAssign => "%=",
            Op::PowAssign => "^=",
            Op::ConcatAssign => "..=",
            Op::BAndAssign => "&=",
            Op::BOrAssign => "|=",
            Op::ShlAssign => "<<=",
            Op::ShrAssign => ">>=",
            Op::IDivAssign => "//=",
            Op::NeAlt => "!=",
            Op::Bang => "!",
            Op::AndAnd => "&&",
            Op::OrOr => "||",
        }
    }
}

// LeakD - made by prostone

impl From<&str> for Op {
    fn from(s: &str) -> Op {
        match s {
            "+" => Op::Add,
            "-" => Op::Sub,
            "*" => Op::Mul,
            "/" => Op::Div,
            "%" => Op::Mod,
            "^" => Op::Pow,
            ".." => Op::Concat,
            "==" => Op::Eq,
            "~=" => Op::Ne,
            "<" => Op::Lt,
            "<=" => Op::Le,
            ">" => Op::Gt,
            ">=" => Op::Ge,
            "and" => Op::And,
            "or" => Op::Or,
            "not" => Op::Not,
            "#" => Op::Len,
            "//" => Op::IDiv,
            "&" => Op::BAnd,
            "|" => Op::BOr,
            "~" => Op::BXor,
            "<<" => Op::Shl,
            ">>" => Op::Shr,
            "+=" => Op::AddAssign,
            "-=" => Op::SubAssign,
            "*=" => Op::MulAssign,
            "/=" => Op::DivAssign,
            "%=" => Op::ModAssign,
            "^=" => Op::PowAssign,
            "..=" => Op::ConcatAssign,
            "&=" => Op::BAndAssign,
            "|=" => Op::BOrAssign,
            "<<=" => Op::ShlAssign,
            ">>=" => Op::ShrAssign,
            "//=" => Op::IDivAssign,
            "!=" => Op::NeAlt,
            "!" => Op::Bang,
            "&&" => Op::AndAnd,
            "||" => Op::OrOr,
            other => panic!("unknown operator {:?}", other),
        }
    }
}

impl std::fmt::Display for Op {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl PartialEq<&str> for Op {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<Op> for &str {
    fn eq(&self, other: &Op) -> bool {
        *self == other.as_str()
    }
}

#[allow(non_snake_case)]
pub fn BinOp(op: &str, left: Node, right: Node) -> Node {
    new_node(Kind::BinOp {
        op: op.into(),
        left,
        right,
    })
}
#[allow(non_snake_case)]
pub fn UnOp(op: &str, operand: Node) -> Node {
    new_node(Kind::UnOp {
        op: op.into(),
        operand,
    })
}
#[allow(non_snake_case)]
pub fn Name(name: &str, var: Option<Var>) -> Node {
    new_node(Kind::Name {
        name: Box::from(name),
        var,
    })
}
pub fn name_with(name: &str, var: Option<Var>) -> Node {
    new_node(Kind::Name {
        name: Box::from(name),
        var,
    })
}
#[allow(non_snake_case)]
pub fn Index(obj: Node, key: Node) -> Node {
    new_node(Kind::Index { obj, key })
}
#[allow(non_snake_case)]
pub fn Call(func: Node, args: Vec<Node>) -> Node {
    new_node(Kind::Call {
        func,
        args: Box::new(args),
    })
}
#[allow(non_snake_case)]
pub fn Method(obj: Node, name: &str, args: Vec<Node>) -> Node {
    new_node(Kind::Method(Box::new(MethodData {
        obj,
        name: name.to_string(),
        args,
    })))
}
#[allow(non_snake_case)]
pub fn Paren(expr: Node) -> Node {
    new_node(Kind::Paren { expr })
}
#[allow(non_snake_case)]
pub fn IfExpr(conds: Vec<Node>, values: Vec<Node>, orelse: Node) -> Node {
    new_node(Kind::IfExpr(Box::new(IfExprData {
        conds,
        values,
        orelse,
    })))
}
#[allow(non_snake_case)]
pub fn Local(names: Vec<String>, exprs: Vec<Node>, attribs: Option<Vec<Option<String>>>) -> Node {
    new_node(Kind::Local(Box::new(LocalStat {
        names,
        exprs,
        attribs,
        vars: None,
    })))
}
#[allow(non_snake_case)]
pub fn Assign(targets: Vec<Node>, exprs: Vec<Node>) -> Node {
    new_node(Kind::Assign {
        targets: Rc::new(targets),
        exprs: Rc::new(exprs),
    })
}
#[allow(non_snake_case)]
pub fn CompoundAssign(op: &str, target: Node, expr: Node) -> Node {
    new_node(Kind::CompoundAssign {
        op: op.into(),
        target,
        expr,
    })
}
#[allow(non_snake_case)]
pub fn CallStat(call: Node) -> Node {
    new_node(Kind::CallStat { call })
}
#[allow(non_snake_case)]
pub fn Do(body: Vec<Node>) -> Node {
    new_node(Kind::Do { body })
}
#[allow(non_snake_case)]
pub fn While(cond: Node, body: Vec<Node>) -> Node {
    new_node(Kind::While {
        cond,
        body: Box::new(body),
    })
}
#[allow(non_snake_case)]
pub fn Repeat(body: Vec<Node>, cond: Node) -> Node {
    new_node(Kind::Repeat {
        body: Box::new(body),
        cond,
    })
}
#[allow(non_snake_case)]
pub fn If(tests: Vec<Node>, blocks: Vec<Vec<Node>>, orelse: Option<Vec<Node>>) -> Node {
    new_node(Kind::If(Box::new(IfStat {
        tests,
        blocks,
        orelse,
    })))
}
#[allow(non_snake_case)]
pub fn NumFor(var: &str, start: Node, stop: Node, step: Option<Node>, body: Vec<Node>) -> Node {
    new_node(Kind::NumFor(Box::new(NumForStat {
        var: var.to_string(),
        start,
        stop,
        step,
        body,
        vars: None,
    })))
}
#[allow(non_snake_case)]
pub fn GenFor(names: Vec<String>, exprs: Vec<Node>, body: Vec<Node>) -> Node {
    new_node(Kind::GenFor(Box::new(GenForStat {
        names,
        exprs,
        body,
        vars: None,
    })))
}
#[allow(non_snake_case)]
pub fn FunctionStat(target: Node, func: Node, is_method: bool) -> Node {
    new_node(Kind::FunctionStat {
        target,
        func,
        is_method,
    })
}
#[allow(non_snake_case)]
pub fn LocalFunction(name: &str, func: Node) -> Node {
    new_node(Kind::LocalFunction(Box::new(LocalFunctionStat {
        name: name.to_string(),
        func,
        vars: None,
    })))
}
#[allow(non_snake_case)]
pub fn Return(exprs: Vec<Node>) -> Node {
    new_node(Kind::Return { exprs })
}
#[allow(non_snake_case)]
pub fn Break() -> Node {
    new_node(Kind::Break)
}
#[allow(non_snake_case)]
pub fn Continue() -> Node {
    new_node(Kind::Continue)
}
#[allow(non_snake_case)]
pub fn Goto(label: &str) -> Node {
    new_node(Kind::Goto {
        label: label.to_string(),
    })
}
#[allow(non_snake_case)]
pub fn Label(label: &str) -> Node {
    new_node(Kind::Label {
        label: label.to_string(),
    })
}
#[allow(non_snake_case)]
pub fn MultiRef(var: Var) -> Node {
    new_node(Kind::MultiRef { var })
}
#[allow(non_snake_case)]
pub fn SelectN(var: Var, index: i64) -> Node {
    new_node(Kind::SelectN { var, index })
}
#[allow(non_snake_case)]
pub fn ClosureExpr(proto: Option<Key>, upvals: Option<Vec<Var>>, func: Option<Node>) -> Node {
    new_node(Kind::ClosureExpr(Box::new(ClosureData {
        proto,
        upvals,
        func,
    })))
}
#[allow(non_snake_case)]
pub fn MultiAssign(var: Var, expr: Node) -> Node {
    new_node(Kind::MultiAssign { var, expr })
}
#[allow(non_snake_case)]
pub fn SetListMulti(table: Node, index: Node, expr: Node) -> Node {
    new_node(Kind::SetListMulti { table, index, expr })
}
#[allow(non_snake_case)]
pub fn Close(var: Node) -> Node {
    new_node(Kind::Close { var })
}

impl Kind {
    pub fn children(&self) -> Vec<Node> {
        let mut out = Vec::new();
        match self {
            Kind::Function(f) => out.extend(f.body.iter().cloned()),
            Kind::Table(fields) => {
                for Field(kind, k, v) in fields {
                    if *kind == FieldKind::Expr {
                        if let Some(k) = k {
                            out.push(k.clone());
                        }
                    }
                    out.push(v.clone());
                }
            }
            Kind::BinOp { left, right, .. } => {
                out.push(left.clone());
                out.push(right.clone());
            }
            Kind::UnOp { operand, .. } => out.push(operand.clone()),
            Kind::Index { obj, key } => {
                out.push(obj.clone());
                out.push(key.clone());
            }
            Kind::Call { func, args } => {
                out.push(func.clone());
                out.extend(args.iter().cloned());
            }
            Kind::Method(d) => {
                out.push(d.obj.clone());
                out.extend(d.args.iter().cloned());
            }
            Kind::Paren { expr } => out.push(expr.clone()),
            Kind::IfExpr(d) => {
                out.extend(d.conds.iter().cloned());
                out.extend(d.values.iter().cloned());
                out.push(d.orelse.clone());
            }
            Kind::ClosureExpr(c) => {
                if let Some(f) = &c.func {
                    out.push(f.clone());
                }
            }
            Kind::Local(l) => out.extend(l.exprs.iter().cloned()),
            Kind::Assign { targets, exprs } => {
                out.extend(targets.iter().cloned());
                out.extend(exprs.iter().cloned());
            }
            Kind::CompoundAssign { target, expr, .. } => {
                out.push(target.clone());
                out.push(expr.clone());
            }
            Kind::CallStat { call } => out.push(call.clone()),
            Kind::Do { body } => out.extend(body.iter().cloned()),
            Kind::While { cond, body } => {
                out.push(cond.clone());
                out.extend(body.iter().cloned());
            }
            Kind::Repeat { body, cond } => {
                out.extend(body.iter().cloned());
                out.push(cond.clone());
            }
            Kind::If(s) => {
                out.extend(s.tests.iter().cloned());
                for b in &s.blocks {
                    out.extend(b.iter().cloned());
                }
                if let Some(o) = &s.orelse {
                    out.extend(o.iter().cloned());
                }
            }
            Kind::NumFor(s) => {
                out.push(s.start.clone());
                out.push(s.stop.clone());
                if let Some(st) = &s.step {
                    out.push(st.clone());
                }
                out.extend(s.body.iter().cloned());
            }
            Kind::GenFor(s) => {
                out.extend(s.exprs.iter().cloned());
                out.extend(s.body.iter().cloned());
            }
            Kind::FunctionStat { target, func, .. } => {
                out.push(target.clone());
                out.push(func.clone());
            }
            Kind::LocalFunction(s) => out.push(s.func.clone()),
            Kind::Return { exprs } => out.extend(exprs.iter().cloned()),
            Kind::MultiAssign { expr, .. } => out.push(expr.clone()),
            Kind::SetListMulti { table, index, expr } => {
                out.push(table.clone());
                out.push(index.clone());
                out.push(expr.clone());
            }
            Kind::Close { var } => out.push(var.clone()),
            _ => {}
        }
        out
    }
}

pub fn walk(node: &Node) -> Vec<Node> {
    let mut stack = vec![node.clone()];
    let mut out = Vec::new();
    while let Some(n) = stack.pop() {
        out.push(n.clone());
        for c in n.k().children() {
            stack.push(c);
        }
    }
    out
}

pub fn walk_block(stats: &[Node]) -> Vec<Node> {
    let mut stack: Vec<Node> = stats.iter().rev().cloned().collect();
    let mut out = Vec::new();
    while let Some(n) = stack.pop() {
        out.push(n.clone());
        for c in n.k().children() {
            stack.push(c);
        }
    }
    out
}

fn copy_var_list(v: &Option<Vec<Var>>) -> Option<Vec<Var>> {
    v.as_ref().map(|x| x.clone())
}

pub fn fresh_copy(n: &Node) -> Node {
    let new = new_node(Kind::Nil);
    {
        let mut slot = new.km();
        *slot = copy_kind(&n.k());
    }
    new
}

// leakd.fr

fn copy_kind(k: &Kind) -> Kind {
    match k {
        Kind::Nil => Kind::Nil,
        Kind::TrueE => Kind::TrueE,
        Kind::FalseE => Kind::FalseE,
        Kind::Number(v) => Kind::Number(v.clone()),
        Kind::Str(s) => Kind::Str(s.clone()),
        Kind::Vararg => Kind::Vararg,
        Kind::Function(f) => Kind::Function(Box::new(FuncExpr {
            params: f.params.clone(),
            is_vararg: f.is_vararg,
            body: f.body.iter().map(fresh_copy).collect(),
            name: f.name.clone(),
            pvars: copy_var_list(&f.pvars),
        })),
        Kind::Table(fields) => Kind::Table(
            fields
                .iter()
                .map(|Field(kind, k, v)| Field(*kind, k.as_ref().map(fresh_copy), fresh_copy(v)))
                .collect(),
        ),
        Kind::BinOp { op, left, right } => Kind::BinOp {
            op: *op,
            left: fresh_copy(left),
            right: fresh_copy(right),
        },
        Kind::UnOp { op, operand } => Kind::UnOp {
            op: *op,
            operand: fresh_copy(operand),
        },
        Kind::Name { name, var } => Kind::Name {
            name: name.clone(),
            var: var.clone(),
        },
        Kind::Index { obj, key } => Kind::Index {
            obj: fresh_copy(obj),
            key: fresh_copy(key),
        },
        Kind::Call { func, args } => Kind::Call {
            func: fresh_copy(func),
            args: Box::new(args.iter().map(fresh_copy).collect()),
        },
        Kind::Method(d) => Kind::Method(Box::new(MethodData {
            obj: fresh_copy(&d.obj),
            name: d.name.clone(),
            args: d.args.iter().map(fresh_copy).collect(),
        })),
        Kind::Paren { expr } => Kind::Paren {
            expr: fresh_copy(expr),
        },
        Kind::IfExpr(d) => Kind::IfExpr(Box::new(IfExprData {
            conds: d.conds.iter().map(fresh_copy).collect(),
            values: d.values.iter().map(fresh_copy).collect(),
            orelse: fresh_copy(&d.orelse),
        })),
        Kind::Local(l) => Kind::Local(Box::new(LocalStat {
            names: l.names.clone(),
            exprs: l.exprs.iter().map(fresh_copy).collect(),
            attribs: l.attribs.clone(),
            vars: copy_var_list(&l.vars),
        })),
        Kind::Assign { targets, exprs } => Kind::Assign {
            targets: Rc::new(targets.iter().map(fresh_copy).collect()),
            exprs: Rc::new(exprs.iter().map(fresh_copy).collect()),
        },
        Kind::CompoundAssign { op, target, expr } => Kind::CompoundAssign {
            op: *op,
            target: fresh_copy(target),
            expr: fresh_copy(expr),
        },
        Kind::CallStat { call } => Kind::CallStat {
            call: fresh_copy(call),
        },
        Kind::Do { body } => Kind::Do {
            body: body.iter().map(fresh_copy).collect(),
        },
        Kind::While { cond, body } => Kind::While {
            cond: fresh_copy(cond),
            body: Box::new(body.iter().map(fresh_copy).collect()),
        },
        Kind::Repeat { body, cond } => Kind::Repeat {
            body: Box::new(body.iter().map(fresh_copy).collect()),
            cond: fresh_copy(cond),
        },
        Kind::If(s) => Kind::If(Box::new(IfStat {
            tests: s.tests.iter().map(fresh_copy).collect(),
            blocks: s
                .blocks
                .iter()
                .map(|b| b.iter().map(fresh_copy).collect())
                .collect(),
            orelse: s
                .orelse
                .as_ref()
                .map(|b| b.iter().map(fresh_copy).collect()),
        })),
        Kind::NumFor(s) => Kind::NumFor(Box::new(NumForStat {
            var: s.var.clone(),
            start: fresh_copy(&s.start),
            stop: fresh_copy(&s.stop),
            step: s.step.as_ref().map(fresh_copy),
            body: s.body.iter().map(fresh_copy).collect(),
            vars: copy_var_list(&s.vars),
        })),
        Kind::GenFor(s) => Kind::GenFor(Box::new(GenForStat {
            names: s.names.clone(),
            exprs: s.exprs.iter().map(fresh_copy).collect(),
            body: s.body.iter().map(fresh_copy).collect(),
            vars: copy_var_list(&s.vars),
        })),
        Kind::FunctionStat {
            target,
            func,
            is_method,
        } => Kind::FunctionStat {
            target: fresh_copy(target),
            func: fresh_copy(func),
            is_method: *is_method,
        },
        Kind::LocalFunction(s) => Kind::LocalFunction(Box::new(LocalFunctionStat {
            name: s.name.clone(),
            func: fresh_copy(&s.func),
            vars: copy_var_list(&s.vars),
        })),
        Kind::Return { exprs } => Kind::Return {
            exprs: exprs.iter().map(fresh_copy).collect(),
        },
        Kind::Break => Kind::Break,
        Kind::Continue => Kind::Continue,
        Kind::Goto { label } => Kind::Goto {
            label: label.clone(),
        },
        Kind::Label { label } => Kind::Label {
            label: label.clone(),
        },
        Kind::Comment { text } => Kind::Comment { text: text.clone() },
        Kind::MultiRef { var } => Kind::MultiRef { var: var.clone() },
        Kind::SelectN { var, index } => Kind::SelectN {
            var: var.clone(),
            index: *index,
        },
        Kind::ClosureExpr(c) => Kind::ClosureExpr(Box::new(ClosureData {
            proto: c.proto.clone(),
            upvals: copy_var_list(&c.upvals),
            func: c.func.as_ref().map(fresh_copy),
        })),
        Kind::MultiAssign { var, expr } => Kind::MultiAssign {
            var: var.clone(),
            expr: fresh_copy(expr),
        },
        Kind::SetListMulti { table, index, expr } => Kind::SetListMulti {
            table: fresh_copy(table),
            index: fresh_copy(index),
            expr: fresh_copy(expr),
        },
        Kind::Close { var } => Kind::Close {
            var: fresh_copy(var),
        },
    }
}

pub fn rewrite_expr(e: &Node, f: &mut dyn FnMut(&Node) -> Option<Node>) -> Node {
    {
        let mut k = e.km();
        match &mut *k {
            Kind::BinOp { left, right, .. } => {
                let l = rewrite_expr(left, f);
                let r = rewrite_expr(right, f);
                *left = l;
                *right = r;
            }
            Kind::UnOp { operand, .. } => {
                *operand = rewrite_expr(operand, f);
            }
            Kind::Index { obj, key } => {
                *obj = rewrite_expr(obj, f);
                *key = rewrite_expr(key, f);
            }
            Kind::Call { func, args } => {
                *func = rewrite_expr(func, f);
                let new: Vec<Node> = args.iter().map(|a| rewrite_expr(a, f)).collect();
                *args = Box::new(new);
            }
            Kind::Method(d) => {
                d.obj = rewrite_expr(&d.obj, f);
                let new: Vec<Node> = d.args.iter().map(|a| rewrite_expr(a, f)).collect();
                d.args = new;
            }
            Kind::Paren { expr } => {
                *expr = rewrite_expr(expr, f);
            }
            Kind::Table(fields) => {
                let new: Vec<Field> = fields
                    .iter()
                    .map(|Field(kind, k, v)| {
                        Field(
                            *kind,
                            if *kind == FieldKind::Expr {
                                k.as_ref().map(|x| rewrite_expr(x, f))
                            } else {
                                k.clone()
                            },
                            rewrite_expr(v, f),
                        )
                    })
                    .collect();
                *fields = new;
            }
            Kind::Function(func) => {
                let body = std::mem::take(&mut func.body);
                rewrite_block(&body, f);
                func.body = body;
            }
            Kind::ClosureExpr(c) => {
                if let Some(func) = c.func.clone() {
                    if let Kind::Function(fd) = &mut *func.km() {
                        let body = std::mem::take(&mut fd.body);
                        rewrite_block(&body, f);
                        fd.body = body;
                    }
                }
            }
            Kind::IfExpr(d) => {
                let c: Vec<Node> = d.conds.iter().map(|x| rewrite_expr(x, f)).collect();
                let v: Vec<Node> = d.values.iter().map(|x| rewrite_expr(x, f)).collect();
                let o = rewrite_expr(&d.orelse, f);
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

pub fn rewrite_block(stats: &[Node], f: &mut dyn FnMut(&Node) -> Option<Node>) {
    for s in stats {
        rewrite_stat(s, f);
    }
}

pub fn rewrite_stat(s: &Node, f: &mut dyn FnMut(&Node) -> Option<Node>) {
    let mut k = s.km();
    match &mut *k {
        Kind::Local(l) => {
            let new: Vec<Node> = l.exprs.iter().map(|x| rewrite_expr(x, f)).collect();
            l.exprs = new;
        }
        Kind::Assign { targets, exprs } => {
            let e: Vec<Node> = exprs.iter().map(|x| rewrite_expr(x, f)).collect();
            let t: Vec<Node> = targets.iter().map(|x| rewrite_expr(x, f)).collect();
            *exprs = Rc::new(e);
            *targets = Rc::new(t);
        }
        Kind::CompoundAssign { target, expr, .. } => {
            *expr = rewrite_expr(expr, f);
            *target = rewrite_expr(target, f);
        }
        Kind::CallStat { call } => {
            *call = rewrite_expr(call, f);
        }
        Kind::Do { body } => rewrite_block(body, f),
        Kind::While { cond, body } => {
            *cond = rewrite_expr(cond, f);
            rewrite_block(body, f);
        }
        Kind::Repeat { body, cond } => {
            rewrite_block(body, f);
            *cond = rewrite_expr(cond, f);
        }
        Kind::If(s) => {
            let t: Vec<Node> = s.tests.iter().map(|x| rewrite_expr(x, f)).collect();
            s.tests = t;
            for b in &s.blocks {
                rewrite_block(b, f);
            }
            if let Some(o) = &s.orelse {
                rewrite_block(o, f);
            }
        }
        Kind::NumFor(s) => {
            s.start = rewrite_expr(&s.start, f);
            s.stop = rewrite_expr(&s.stop, f);
            if let Some(st) = &s.step {
                s.step = Some(rewrite_expr(st, f));
            }
            rewrite_block(&s.body, f);
        }
        Kind::GenFor(s) => {
            let e: Vec<Node> = s.exprs.iter().map(|x| rewrite_expr(x, f)).collect();
            s.exprs = e;
            rewrite_block(&s.body, f);
        }
        Kind::FunctionStat { target, func, .. } => {
            *target = rewrite_expr(target, f);
            if let Kind::Function(fd) = &mut *func.km() {
                let body = std::mem::take(&mut fd.body);
                rewrite_block(&body, f);
                fd.body = body;
            }
        }
        Kind::LocalFunction(s) => {
            if let Kind::Function(fd) = &mut *s.func.km() {
                let body = std::mem::take(&mut fd.body);
                rewrite_block(&body, f);
                fd.body = body;
            }
        }
        Kind::Return { exprs } => {
            let e: Vec<Node> = exprs.iter().map(|x| rewrite_expr(x, f)).collect();
            *exprs = e;
        }
        Kind::MultiAssign { expr, .. } => {
            *expr = rewrite_expr(expr, f);
        }
        Kind::SetListMulti { table, index, expr } => {
            *table = rewrite_expr(table, f);
            *index = rewrite_expr(index, f);
            *expr = rewrite_expr(expr, f);
        }
        _ => {}
    }
}

pub const KEYWORDS: &[&str] = &[
    "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "goto", "if", "in",
    "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while",
];

pub fn is_keyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

pub fn is_ident(s: &str) -> bool {
    let mut it = s.chars();
    match it.next() {
        Some(c) if c == '_' || c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    if !it.all(|c| c == '_' || c.is_ascii_alphanumeric()) {
        return false;
    }
    !is_keyword(s)
}

pub fn long_bracket(s: &str) -> String {
    let mut level = 0usize;
    loop {
        let close = format!("]{}]", "=".repeat(level));
        if !s.contains(&close) {
            break;
        }
        level += 1;
    }
    let eq = "=".repeat(level);
    format!("[{}[\n{}{}]{}]", eq, s, "]", eq).replace("]}}", "]")
}

pub fn quote_string(s: &str) -> String {
    let raw: Vec<u8> = s.chars().map(|c| c as u32 as u8).collect();
    let decoded = crate::common::py::decode_utf8(&raw);
    let utf8_ok = decoded.is_some();
    let chars: Vec<char> = decoded.unwrap_or_else(|| s.chars().collect());
    let q = if chars.contains(&'"') && !chars.contains(&'\'') {
        '\''
    } else {
        '"'
    };
    let mut out = String::new();
    out.push(q);
    for (idx, ch) in chars.iter().enumerate() {
        let o = *ch as u32;
        if *ch == q {
            out.push('\\');
            out.push(q);
        } else if *ch == '\\' {
            out.push_str("\\\\");
        } else if *ch == '\n' {
            out.push_str("\\n");
        } else if *ch == '\t' {
            out.push_str("\\t");
        } else if *ch == '\r' {
            out.push_str("\\r");
        } else if o < 32 || o == 127 || (o >= 128 && !utf8_ok) {
            let nxt = chars.get(idx + 1).copied();
            if nxt.map(is_digit_char).unwrap_or(false) {
                out.push_str(&format!("\\{:03}", o));
            } else {
                out.push_str(&format!("\\{}", o));
            }
        } else if o >= 128
            && ((0x80..0xA0).contains(&o)
                || o == 0x2028
                || o == 0x2029
                || o == 0xFEFF
                || (0xD800..0xE000).contains(&o))
        {
            let mut buf = [0u8; 4];
            let enc = ch.encode_utf8(&mut buf);
            for b in enc.as_bytes() {
                out.push_str(&format!("\\{}", b));
            }
            if chars
                .get(idx + 1)
                .map(|c| is_digit_char(*c))
                .unwrap_or(false)
            {
                if let Some(pos) = out.rfind('\\') {
                    let n: u32 = out[pos + 1..].parse().unwrap_or(0);
                    out.truncate(pos);
                    out.push_str(&format!("\\{:03}", n));
                }
            }
        } else {
            out.push(*ch);
        }
    }
    out.push(q);
    out
}

// leakd.fr - by prostone

pub fn source_string_literal(s: &str) -> Option<String> {
    if s.matches('\n').count() < 1 || s.chars().count() < 48 {
        return None;
    }
    let raw: Vec<u8> = s.chars().map(|c| c as u32 as u8).collect();
    if crate::common::py::decode_utf8(&raw).is_none() {
        return None;
    }
    let chunk = crate::syntax::parser::parse(s).ok()?;
    let mut has_code = false;
    for st in walk_block(&chunk) {
        if matches!(
            &*st.k(),
            Kind::Assign { .. }
                | Kind::Local(_)
                | Kind::LocalFunction(_)
                | Kind::FunctionStat { .. }
                | Kind::If(_)
                | Kind::While { .. }
                | Kind::Repeat { .. }
                | Kind::NumFor(_)
                | Kind::GenFor(_)
                | Kind::Do { .. }
                | Kind::Return { .. }
        ) {
            has_code = true;
            break;
        }
    }
    if has_code {
        Some(long_bracket(s))
    } else {
        None
    }
}

pub struct Printer {
    pub indent: String,
    pub lines: Vec<String>,
    last_idx: Option<usize>,
}

impl Printer {
    pub fn new(indent: &str) -> Printer {
        Printer {
            indent: indent.to_string(),
            lines: Vec::new(),
            last_idx: None,
        }
    }

    pub fn emit(&mut self, depth: usize, text: &str) {
        let mut line = self.indent.repeat(depth);
        line.push_str(text);
        self.lines.push(line);
    }

    pub fn expr(&mut self, e: &Node, depth: usize) -> String {
        let k = e.k();
        match &*k {
            Kind::Name { name, .. } => name.to_string(),
            Kind::Number(v) => format_number(&v.to_num()),
            Kind::Str(s) => {
                if let Some(ls) = source_string_literal(s) {
                    ls
                } else {
                    quote_string(s)
                }
            }
            Kind::Nil => "nil".to_string(),
            Kind::TrueE => "true".to_string(),
            Kind::FalseE => "false".to_string(),
            Kind::Vararg => "...".to_string(),
            Kind::Paren { expr } => {
                let inner = self.expr(expr, depth);
                format!("({})", inner)
            }
            Kind::Index { obj, key } => {
                let obj_s = self.prefix(obj, depth);
                let key_s = match &*key.k() {
                    Kind::Str(s) if is_ident(s) => format!(".{}", s),
                    _ => format!("[{}]", self.expr(key, depth)),
                };
                format!("{}{}", obj_s, key_s)
            }
            Kind::Call { func, args } => {
                let f = self.prefix(func, depth);
                let a = self.args(args, depth);
                format!("{}{}", f, a)
            }
            Kind::Method(d) => {
                let o = self.prefix(&d.obj, depth);
                let a = self.args(&d.args, depth);
                format!("{}:{}{}", o, d.name, a)
            }
            Kind::Function(f) => self.funcexpr(e, f, depth),
            Kind::Table(fields) => self.table(fields, depth),
            Kind::BinOp { op, left, right } => self.binop(op.as_str(), left, right, depth),
            Kind::UnOp { op, operand } => self.unop(op.as_str(), operand, depth),
            Kind::MultiRef { var } => format!("<{}...>", crate::ir::var::var_name(var)),
            Kind::SelectN { var, index } => {
                format!("<{}#{}>", crate::ir::var::var_name(var), index)
            }
            Kind::ClosureExpr(c) => {
                if let Some(func) = &c.func {
                    if let Kind::Function(f) = &*func.k() {
                        self.funcexpr(func, f, depth)
                    } else {
                        let p = c.proto.as_ref().map(key_str).unwrap_or_default();
                        format!("<closure {}>", p)
                    }
                } else {
                    let p = c.proto.as_ref().map(key_str).unwrap_or_default();
                    format!("<closure {}>", p)
                }
            }
            Kind::IfExpr(d) => {
                let IfExprData {
                    conds,
                    values,
                    orelse,
                } = &**d;
                let mut parts = String::new();
                for (i, (c, v)) in conds.iter().zip(values.iter()).enumerate() {
                    let cs = self.expr(c, depth);
                    let vs = self.expr(v, depth);
                    parts.push_str(if i == 0 { "if " } else { " elseif " });
                    parts.push_str(&cs);
                    parts.push_str(" then ");
                    parts.push_str(&vs);
                }
                let os = self.expr(orelse, depth);
                parts.push_str(" else ");
                parts.push_str(&os);
                parts
            }
            _ => panic!("cannot print {:?}", kind_name(&k)),
        }
    }

    fn prefix(&mut self, e: &Node, depth: usize) -> String {
        match &*e.k() {
            Kind::Name { .. }
            | Kind::Index { .. }
            | Kind::Call { .. }
            | Kind::Method(_)
            | Kind::Paren { .. } => self.expr(e, depth),
            _ => {
                let s = self.expr(e, depth);
                format!("({})", s)
            }
        }
    }

    const WRAP_ARGS: usize = 100;

    fn args(&mut self, args: &[Node], depth: usize) -> String {
        let items: Vec<String> = args.iter().map(|a| self.expr(a, depth)).collect();
        let one = format!("({})", items.join(", "));
        if items.len() < 2
            || one.chars().count() <= Self::WRAP_ARGS
            || items.iter().any(|it| it.contains('\n'))
        {
            return one;
        }
        let ind = self.indent.repeat(depth + 1);
        let items: Vec<String> = args.iter().map(|a| self.expr(a, depth + 1)).collect();
        let mut out = String::from("(\n");
        out.push_str(
            &items
                .iter()
                .map(|it| format!("{}{}", ind, it))
                .collect::<Vec<_>>()
                .join(",\n"),
        );
        out.push('\n');
        out.push_str(&self.indent.repeat(depth));
        out.push(')');
        out
    }

    fn table(&mut self, fields: &[Field], depth: usize) -> String {
        if fields.is_empty() {
            return "{}".to_string();
        }
        let mut items = Vec::new();
        for Field(kind, k, v) in fields {
            let named_key = matches!(kind, FieldKind::Named)
                || match k {
                    Some(n) => matches!(&*n.k(), Kind::Str(s) if is_ident(s)),
                    None => false,
                };
            if *kind == FieldKind::Pos {
                items.push(self.expr(v, depth + 1));
            } else if named_key {
                let kn = match k {
                    Some(n) => match &*n.k() {
                        Kind::Str(s) => s.to_string(),
                        _ => self.expr(n, 0),
                    },
                    None => String::new(),
                };
                let vs = self.expr(v, depth + 1);
                items.push(format!("{} = {}", kn, vs));
            } else {
                let ks = k
                    .as_ref()
                    .map(|n| self.expr(n, depth + 1))
                    .unwrap_or_default();
                let vs = self.expr(v, depth + 1);
                items.push(format!("[{}] = {}", ks, vs));
            }
        }
        let one = format!("{{{}}}", items.join(", "));
        if one.chars().count() <= 100 && !one.contains('\n') {
            return one;
        }
        let ind = self.indent.repeat(depth + 1);
        let mut out = String::from("{\n");
        for it in &items {
            out.push_str(&ind);
            out.push_str(it);
            out.push_str(",\n");
        }
        out.push_str(&self.indent.repeat(depth));
        out.push('}');
        out
    }

    fn binop(&mut self, op: &str, left: &Node, right: &Node, depth: usize) -> String {
        let (lp, rp) = bin_pri(op);
        let mut ls = self.expr(left, depth);
        if needs_paren(self, left, lp, false) {
            ls = format!("({})", ls);
        }
        let mut rs = self.expr(right, depth);
        if needs_paren(self, right, rp, true) {
            rs = format!("({})", rs);
        }
        format!("{} {} {}", ls, op, rs)
    }

    fn unop(&mut self, op: &str, operand: &Node, depth: usize) -> String {
        let mut s = self.expr(operand, depth);
        let needs = match &*operand.k() {
            Kind::BinOp { op: o, .. } => {
                let (lpri, _) = bin_pri(o.as_str());
                let wrap = lpri < UNARY_PRI + 2 || *o != "^";
                wrap || *o != "^"
            }
            Kind::IfExpr { .. } => true,
            _ => false,
        };
        if needs {
            s = format!("({})", s);
        }
        if op == "not" {
            format!("not {}", s)
        } else if op == "-" && s.starts_with('-') {
            format!("- {}", s)
        } else {
            format!("{}{}", op, s)
        }
    }

    fn funcexpr(&mut self, _fnode: &Node, f: &FuncExpr, depth: usize) -> String {
        let mut params = f.params.clone();
        if f.is_vararg {
            params.push("...".to_string());
        }
        let head = format!("function({})", params.join(", "));
        if f.body.is_empty() {
            return format!("{} end", head);
        }
        let mut sub = Printer::new(&self.indent);
        sub.block(&f.body, depth + 1);
        let body = sub.lines.join("\n");
        format!("{}\n{}\n{}end", head, body, self.indent.repeat(depth))
    }

    pub fn block(&mut self, stats: &[Node], depth: usize) {
        let saved = self.last_idx;
        self.last_idx = None;
        let spaced = stats
            .iter()
            .filter(|s| !matches!(&*s.k(), Kind::Comment { .. } | Kind::Close { .. }))
            .count()
            >= 3;
        let mut prev_multi: Option<bool> = None;
        let mut head: Option<usize> = None;
        for s in stats {
            let start = self.lines.len();
            self.stat(s, depth, None);
            if matches!(&*s.k(), Kind::Comment { .. } | Kind::Close { .. }) {
                if head.is_none() && matches!(&*s.k(), Kind::Comment { .. }) {
                    head = Some(start);
                }
                continue;
            }
            let multi = self.lines.len() - start > 1
                || (start < self.lines.len() && self.lines[start].contains('\n'));
            if spaced && prev_multi.is_some() && (multi || prev_multi.unwrap()) {
                let at = head.unwrap_or(start);
                self.lines.insert(at, String::new());
            }
            head = None;
            prev_multi = Some(multi);
            self.last_idx = Some(self.lines.len() - 1);
        }
        self.last_idx = saved;
    }

    pub fn stat(&mut self, s: &Node, depth: usize, _prev: Option<&Node>) {
        let k = s.k();
        let ind = depth;
        match &*k {
            Kind::Local(l) => {
                let names = if let Some(attribs) = &l.attribs {
                    l.names
                        .iter()
                        .zip(attribs.iter())
                        .map(|(n, a)| match a {
                            Some(a) => format!("{} <{}>", n, a),
                            None => n.clone(),
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                } else {
                    l.names.join(", ")
                };
                if !l.exprs.is_empty() {
                    let mut parts = Vec::new();
                    let exprs = l.exprs.clone();
                    for x in &exprs {
                        parts.push(self.expr(x, depth));
                    }
                    self.emit(ind, &format!("local {} = {}", names, parts.join(", ")));
                } else {
                    self.emit(ind, &format!("local {}", names));
                }
            }
            Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                let expr0 = exprs[0].clone();
                if let Kind::Function(f) = &*expr0.k() {
                    if let Some(name) = self.func_name(&targets[0]) {
                        let mut params = f.params.clone();
                        let mut name = name;
                        if !params.is_empty()
                            && params[0] == "self"
                            && matches!(&*targets[0].k(), Kind::Index { .. })
                        {
                            params.remove(0);
                            if let Some(pos) = name.rfind('.') {
                                name = format!("{}:{}", &name[..pos], &name[pos + 1..]);
                            }
                        }
                        if f.is_vararg {
                            params.push("...".to_string());
                        }
                        self.emit(ind, &format!("function {}({})", name, params.join(", ")));
                        let body = f.body.clone();
                        self.block(&body, depth + 1);
                        self.emit(ind, "end");
                        return;
                    }
                }
                let mut tparts = Vec::new();
                for x in targets.iter() {
                    tparts.push(self.expr(x, depth));
                }
                let mut eparts = Vec::new();
                for x in exprs.iter() {
                    eparts.push(self.expr(x, depth));
                }
                let lhs = self.guard(&tparts.join(", "));
                self.emit(ind, &format!("{} = {}", lhs, eparts.join(", ")));
            }
            Kind::Assign { targets, exprs } => {
                let mut tparts = Vec::new();
                for x in targets.iter() {
                    tparts.push(self.expr(x, depth));
                }
                let mut eparts = Vec::new();
                for x in exprs.iter() {
                    eparts.push(self.expr(x, depth));
                }
                let lhs = self.guard(&tparts.join(", "));
                self.emit(ind, &format!("{} = {}", lhs, eparts.join(", ")));
            }
            Kind::CompoundAssign { op, target, expr } => {
                let t = self.expr(target, depth);
                let t = self.guard(&t);
                let e = self.expr(expr, depth);
                self.emit(ind, &format!("{} {}= {}", t, op, e));
            }
            Kind::CallStat { call } => {
                let c = self.expr(call, depth);
                let c = self.guard(&c);
                self.emit(ind, &c);
            }
            Kind::Do { body } => {
                self.emit(ind, "do");
                let body = body.clone();
                self.block(&body, depth + 1);
                self.emit(ind, "end");
            }
            Kind::While { cond, body } => {
                let h = self.header("while", cond, "do", depth);
                self.emit(ind, &h);
                let body = body.clone();
                self.block(&body, depth + 1);
                self.emit(ind, "end");
            }
            Kind::Repeat { body, cond } => {
                self.emit(ind, "repeat");
                let body = body.clone();
                self.block(&body, depth + 1);
                let c = self.expr(cond, depth);
                self.emit(ind, &format!("until {}", c));
            }
            Kind::If(st) => {
                for (i, (c, b)) in st.tests.iter().zip(st.blocks.iter()).enumerate() {
                    let h = self.header(if i == 0 { "if" } else { "elseif" }, c, "then", depth);
                    self.emit(ind, &h);
                    let body = b.clone();
                    self.block(&body, depth + 1);
                }
                if let Some(o) = &st.orelse {
                    self.emit(ind, "else");
                    let body = o.clone();
                    self.block(&body, depth + 1);
                }
                self.emit(ind, "end");
            }
            Kind::NumFor(st) => {
                let mut h = format!(
                    "for {} = {}, {}",
                    st.var,
                    self.expr(&st.start, depth),
                    self.expr(&st.stop, depth)
                );
                if let Some(step) = &st.step {
                    h.push_str(", ");
                    h.push_str(&self.expr(step, depth));
                }
                h.push_str(" do");
                self.emit(ind, &h);
                let body = st.body.clone();
                self.block(&body, depth + 1);
                self.emit(ind, "end");
            }
            Kind::GenFor(st) => {
                let mut exprs = st.exprs.clone();
                while exprs.len() > 1 && matches!(&*exprs.last().unwrap().k(), Kind::Nil) {
                    exprs.pop();
                }
                let mut parts = Vec::new();
                for x in &exprs {
                    parts.push(self.expr(x, depth));
                }
                let h = format!("for {} in {} do", st.names.join(", "), parts.join(", "));
                self.emit(ind, &h);
                let body = st.body.clone();
                self.block(&body, depth + 1);
                self.emit(ind, "end");
            }
            Kind::FunctionStat {
                func,
                is_method,
                target,
            } => {
                let (mut params, f_vararg, f_body) = match &*func.k() {
                    Kind::Function(f) => (f.params.clone(), f.is_vararg, f.body.clone()),
                    _ => panic!("FunctionStat func is not a function"),
                };
                let name = if *is_method {
                    if !params.is_empty() {
                        params.remove(0);
                    }
                    let obj = match &*target.k() {
                        Kind::Index { obj, key } => {
                            let obj_s = self.expr(obj, depth);
                            let key_s = match &*key.k() {
                                Kind::Str(s) => s.to_string(),
                                _ => String::new(),
                            };
                            format!("{}:{}", obj_s, key_s)
                        }
                        _ => self.expr(target, depth),
                    };
                    obj
                } else {
                    self.expr(target, depth)
                };
                if f_vararg {
                    params.push("...".to_string());
                }
                self.emit(ind, &format!("function {}({})", name, params.join(", ")));
                self.block(&f_body, depth + 1);
                self.emit(ind, "end");
            }
            Kind::LocalFunction(st) => {
                let (mut params, f_vararg, f_body) = match &*st.func.k() {
                    Kind::Function(f) => (f.params.clone(), f.is_vararg, f.body.clone()),
                    _ => panic!("LocalFunction func is not a function"),
                };
                if f_vararg {
                    params.push("...".to_string());
                }
                self.emit(
                    ind,
                    &format!("local function {}({})", st.name, params.join(", ")),
                );
                self.block(&f_body, depth + 1);
                self.emit(ind, "end");
            }
            Kind::Return { exprs } => {
                if !exprs.is_empty() {
                    let mut parts = Vec::new();
                    for x in exprs.clone() {
                        parts.push(self.expr(&x, depth));
                    }
                    self.emit(ind, &format!("return {}", parts.join(", ")));
                } else {
                    self.emit(ind, "return");
                }
            }
            Kind::Break => self.emit(ind, "break"),
            Kind::Continue => self.emit(ind, "continue"),
            Kind::Goto { label } => self.emit(ind, &format!("goto {}", label)),
            Kind::Label { label } => self.emit(ind, &format!("::{}::", label)),
            Kind::Comment { text } => {
                for ln in text.split('\n') {
                    self.emit(ind, &format!("-- {}", ln));
                }
            }
            Kind::MultiAssign { var, expr } => {
                let e = self.expr(expr, depth);
                self.emit(
                    ind,
                    &format!("{}... := {}", crate::ir::var::var_name(var), e),
                );
            }
            Kind::Close { var } => {
                let e = self.expr(var, depth);
                self.emit(ind, &format!("-- close {}", e));
            }
            Kind::SetListMulti { table, index, expr } => {
                let t = self.expr(table, depth);
                let i = self.expr(index, depth);
                let e = self.expr(expr, depth);
                self.emit(
                    ind,
                    &format!(
                        "table.move(table.pack({}), 1, select(\"#\", {}), {}, {}) --[[setlist]]",
                        e, e, i, t
                    ),
                );
            }
            _ => panic!("cannot print stat {:?}", kind_name(&k)),
        }
    }

    const WRAP_HEADER: usize = 120;

    fn header(&mut self, kw: &str, cond: &Node, end: &str, depth: usize) -> String {
        let one = format!("{} {} {}", kw, self.expr(cond, depth), end);
        if one.contains('\n') || depth * 4 + one.chars().count() <= Self::WRAP_HEADER {
            return one;
        }
        let (op, ops) = match &*cond.k() {
            Kind::BinOp { op, .. } if *op == "and" || *op == "or" => {
                let mut ops = Vec::new();
                let mut e = cond.clone();
                loop {
                    let next = match &*e.k() {
                        Kind::BinOp { op: o, left, right } if *o == *op => {
                            ops.push(right.clone());
                            left.clone()
                        }
                        _ => break,
                    };
                    e = next;
                }
                ops.push(e);
                ops.reverse();
                (*op, ops)
            }
            _ => return one,
        };
        if ops.len() < 3 {
            return one;
        }
        let (lp, rp) = bin_pri(op.as_str());
        let ind = self.indent.repeat(depth + 1);
        let mut parts = Vec::new();
        for (i, o) in ops.iter().enumerate() {
            let mut txt = self.expr(o, depth + 1);
            if needs_paren(self, o, if i == 0 { lp } else { rp }, i > 0) {
                txt = format!("({})", txt);
            }
            parts.push(format!(
                "{}{}{}",
                ind,
                if i > 0 {
                    format!("{} ", op)
                } else {
                    String::new()
                },
                txt
            ));
        }
        format!(
            "{}\n{}\n{}{}",
            kw,
            parts.join("\n"),
            self.indent.repeat(depth),
            end
        )
    }

    fn func_name(&self, tg: &Node) -> Option<String> {
        let mut parts = Vec::new();
        let mut cur = tg.clone();
        loop {
            let next: Node = match &*cur.k() {
                Kind::Index { obj, key } => {
                    match &*key.k() {
                        Kind::Str(s) if is_ident(s) => parts.push(s.to_string()),
                        _ => return None,
                    }
                    obj.clone()
                }
                Kind::Name { name, .. } => {
                    parts.push(name.to_string());
                    break;
                }
                _ => return None,
            };
            cur = next;
        }
        parts.reverse();
        Some(parts.join("."))
    }

    fn guard(&mut self, text: &str) -> String {
        if text.starts_with('(') {
            if let Some(idx) = self.last_idx {
                if !self.lines[idx].ends_with(';') {
                    self.lines[idx].push(';');
                }
            }
        }
        text.to_string()
    }
}

pub fn kind_name(k: &Kind) -> &'static str {
    match k {
        Kind::Nil => "Nil",
        Kind::TrueE => "TrueE",
        Kind::FalseE => "FalseE",
        Kind::Number(_) => "Number",
        Kind::Str(_) => "String",
        Kind::Vararg => "Vararg",
        Kind::Function(_) => "Function",
        Kind::Table(_) => "Table",
        Kind::BinOp { .. } => "BinOp",
        Kind::UnOp { .. } => "UnOp",
        Kind::Name { .. } => "Name",
        Kind::Index { .. } => "Index",
        Kind::Call { .. } => "Call",
        Kind::Method { .. } => "Method",
        Kind::Paren { .. } => "Paren",
        Kind::IfExpr { .. } => "IfExpr",
        Kind::Local(_) => "Local",
        Kind::Assign { .. } => "Assign",
        Kind::CompoundAssign { .. } => "CompoundAssign",
        Kind::CallStat { .. } => "CallStat",
        Kind::Do { .. } => "Do",
        Kind::While { .. } => "While",
        Kind::Repeat { .. } => "Repeat",
        Kind::If(_) => "If",
        Kind::NumFor(_) => "NumFor",
        Kind::GenFor(_) => "GenFor",
        Kind::FunctionStat { .. } => "FunctionStat",
        Kind::LocalFunction(_) => "LocalFunction",
        Kind::Return { .. } => "Return",
        Kind::Break => "Break",
        Kind::Continue => "Continue",
        Kind::Goto { .. } => "Goto",
        Kind::Label { .. } => "Label",
        Kind::Comment { .. } => "Comment",
        Kind::MultiRef { .. } => "MultiRef",
        Kind::SelectN { .. } => "SelectN",
        Kind::ClosureExpr(_) => "ClosureExpr",
        Kind::MultiAssign { .. } => "MultiAssign",
        Kind::SetListMulti { .. } => "SetListMulti",
        Kind::Close { .. } => "Close",
    }
}

fn key_str(k: &Key) -> String {
    match k {
        Key::Id(i) => i.to_string(),
        Key::Str(s) => s.clone(),
        Key::Num(n) => n.to_string(),
        Key::Tuple(v) => format!("({})", v.iter().map(key_str).collect::<Vec<_>>().join(", ")),
    }
}

pub const UNARY_PRI: i32 = 8;

pub fn bin_pri(op: &str) -> (i32, i32) {
    match op {
        "+" | "-" => (6, 6),
        "*" | "/" | "%" | "//" => (7, 7),
        "^" => (10, 9),
        ".." => (5, 4),
        "==" | "~=" | "<" | "<=" | ">" | ">=" => (3, 3),
        "and" => (2, 2),
        "or" => (1, 1),
        _ => (0, 0),
    }
}

fn needs_paren(_p: &mut Printer, sub: &Node, pri: i32, is_right: bool) -> bool {
    match &*sub.k() {
        Kind::BinOp { op, .. } => {
            let (slp, srp) = bin_pri(op.as_str());
            if is_right {
                slp <= pri
            } else {
                srp < pri || slp < pri
            }
        }
        Kind::UnOp { .. } => pri > UNARY_PRI,
        Kind::IfExpr { .. } => true,
        Kind::Function(_) => false,
        Kind::Number(v) => {
            !is_right
                && match v.to_num() {
                    Num::Int(i) => i < 0,
                    Num::Float(f) => f < 0.0 || f.is_sign_negative(),
                }
                && pri > UNARY_PRI
        }
        _ => false,
    }
}

pub fn to_source(stats: &[Node], indent: &str, width: Option<usize>) -> String {
    if let Some(w) = width {
        return crate::output::pretty::to_source(stats, indent, w);
    }
    let mut p = Printer::new(indent);
    p.block(stats, 0);
    let mut out = p.lines.join("\n");
    out.push('\n');
    out
}

pub fn expr_to_source(e: &Node) -> String {
    Printer::new("\t").expr(e, 0)
}

// prostone - leakd.fr
