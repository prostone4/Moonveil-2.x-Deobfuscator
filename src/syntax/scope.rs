// Made by LeakD

use std::collections::HashMap;

use crate::ir::var::{scope_var, Var};
use crate::syntax::ast::{Kind, Node};

pub struct Resolver {
    pub scopes: Vec<HashMap<String, Var>>,
    pub funcs: Vec<Node>,
    pub all_vars: Vec<Var>,
}

#[allow(non_camel_case_types)]
pub type _Resolver = Resolver;

impl Resolver {
    pub fn new() -> Resolver {
        Resolver {
            scopes: Vec::new(),
            funcs: Vec::new(),
            all_vars: Vec::new(),
        }
    }

    pub fn declare(&mut self, name: &str, kind: &str) -> Var {
        let func = self.funcs.last().cloned();
        let v = scope_var(name, kind, func);
        self.scopes
            .last_mut()
            .expect("declare() requires an active scope")
            .insert(name.to_string(), v.clone());
        self.all_vars.push(v.clone());
        v
    }

    pub fn lookup(&self, name: &str) -> Option<Var> {
        for sc in self.scopes.iter().rev() {
            if let Some(v) = sc.get(name) {
                return Some(v.clone());
            }
        }
        None
    }

    pub fn ref_(&mut self, node: &Node, write: bool) {
        let name = match &*node.k() {
            Kind::Name { name, .. } => name.clone(),
            _ => panic!("scope.ref called on a non-Name node"),
        };
        let v = self.lookup(&name);
        {
            if let Kind::Name { var, .. } = &mut *node.km() {
                *var = v.clone();
            }
        }
        if let Some(v) = v {
            {
                let mut d = v.borrow_mut();
                if write {
                    d.writes.push(node.clone());
                } else {
                    d.reads.push(node.clone());
                }
            }
            let d = v.borrow();
            let captured = match self.funcs.last() {
                Some(cur) => d
                    .func
                    .as_ref()
                    .map_or(true, |f| !crate::syntax::ast::same(f, cur)),
                None => d.func.is_some(),
            };
            drop(d);
            if captured {
                v.borrow_mut().captured = true;
            }
        }
    }

    pub fn block(&mut self, stats: &[Node], new_scope: bool) {
        if new_scope {
            self.scopes.push(HashMap::new());
        }
        for s in stats {
            self.stat(s);
        }
        if new_scope {
            self.scopes.pop();
        }
    }

    pub fn stat(&mut self, s: &Node) {
        enum StatWork {
            Local {
                names: Vec<String>,
                exprs: Vec<Node>,
            },
            Assign {
                targets: Vec<Node>,
                exprs: Vec<Node>,
            },
            Compound {
                target: Node,
                expr: Node,
            },
            Call(Node),
            Do(Vec<Node>),
            While {
                cond: Node,
                body: Vec<Node>,
            },
            Repeat {
                body: Vec<Node>,
                cond: Node,
            },
            If {
                tests: Vec<Node>,
                blocks: Vec<Vec<Node>>,
                orelse: Option<Vec<Node>>,
            },
            NumFor {
                var: String,
                start: Node,
                stop: Node,
                step: Option<Node>,
                body: Vec<Node>,
            },
            GenFor {
                names: Vec<String>,
                exprs: Vec<Node>,
                body: Vec<Node>,
            },
            FunctionStat {
                target: Node,
                func: Node,
            },
            LocalFunction {
                name: String,
                func: Node,
            },
            Return(Vec<Node>),
            Nothing,
        }

        let work = match &*s.k() {
            Kind::Local(l) => StatWork::Local {
                names: l.names.clone(),
                exprs: l.exprs.clone(),
            },
            Kind::Assign { targets, exprs } => StatWork::Assign {
                targets: (**targets).clone(),
                exprs: (**exprs).clone(),
            },
            Kind::CompoundAssign { target, expr, .. } => StatWork::Compound {
                target: target.clone(),
                expr: expr.clone(),
            },
            Kind::CallStat { call } => StatWork::Call(call.clone()),
            Kind::Do { body } => StatWork::Do(body.clone()),
            Kind::While { cond, body } => StatWork::While {
                cond: cond.clone(),
                body: body.as_ref().clone(),
            },
            Kind::Repeat { body, cond } => StatWork::Repeat {
                body: body.as_ref().clone(),
                cond: cond.clone(),
            },
            Kind::If(st) => StatWork::If {
                tests: st.tests.clone(),
                blocks: st.blocks.clone(),
                orelse: st.orelse.clone(),
            },
            Kind::NumFor(st) => StatWork::NumFor {
                var: st.var.clone(),
                start: st.start.clone(),
                stop: st.stop.clone(),
                step: st.step.clone(),
                body: st.body.clone(),
            },
            Kind::GenFor(st) => StatWork::GenFor {
                names: st.names.clone(),
                exprs: st.exprs.clone(),
                body: st.body.clone(),
            },
            Kind::FunctionStat { target, func, .. } => StatWork::FunctionStat {
                target: target.clone(),
                func: func.clone(),
            },
            Kind::LocalFunction(st) => StatWork::LocalFunction {
                name: st.name.clone(),
                func: st.func.clone(),
            },
            Kind::Return { exprs } => StatWork::Return(exprs.clone()),
            Kind::Break
            | Kind::Continue
            | Kind::Goto { .. }
            | Kind::Label { .. }
            | Kind::Comment { .. } => StatWork::Nothing,
            _ => panic!("scope.resolve: unsupported statement"),
        };

        match work {
            StatWork::Local { names, exprs } => {
                for e in &exprs {
                    self.expr(e);
                }
                let vs: Vec<Var> = names.iter().map(|n| self.declare(n, "local")).collect();
                for v in &vs {
                    v.borrow_mut().decl = Some(s.clone());
                }
                if let Kind::Local(l) = &mut *s.km() {
                    l.vars = Some(vs);
                }
            }
            StatWork::Assign { targets, exprs } => {
                for e in &exprs {
                    self.expr(e);
                }
                for tg in &targets {
                    if matches!(&*tg.k(), Kind::Name { .. }) {
                        self.ref_(tg, true);
                    } else {
                        self.expr(tg);
                    }
                }
            }
            StatWork::Compound { target, expr } => {
                self.expr(&expr);
                if matches!(&*target.k(), Kind::Name { .. }) {
                    self.ref_(&target, true);
                    let var = match &*target.k() {
                        Kind::Name { var, .. } => var.clone(),
                        _ => None,
                    };
                    if let Some(v) = var {
                        v.borrow_mut().reads.push(target.clone());
                    }
                } else {
                    self.expr(&target);
                }
            }
            StatWork::Call(call) => self.expr(&call),
            StatWork::Do(body) => self.block(&body, true),
            StatWork::While { cond, body } => {
                self.expr(&cond);
                self.block(&body, true);
            }
            StatWork::Repeat { body, cond } => {
                self.scopes.push(HashMap::new());
                self.block(&body, false);
                self.expr(&cond);
                self.scopes.pop();
            }
            StatWork::If {
                tests,
                blocks,
                orelse,
            } => {
                for (c, b) in tests.iter().zip(blocks.iter()) {
                    self.expr(c);
                    self.block(b, true);
                }
                if let Some(o) = &orelse {
                    self.block(o, true);
                }
            }
            StatWork::NumFor {
                var,
                start,
                stop,
                step,
                body,
            } => {
                self.expr(&start);
                self.expr(&stop);
                if let Some(st) = &step {
                    self.expr(st);
                }
                self.scopes.push(HashMap::new());
                let v = self.declare(&var, "for");
                if let Kind::NumFor(st) = &mut *s.km() {
                    st.vars = Some(vec![v]);
                }
                self.block(&body, true);
                self.scopes.pop();
            }
            StatWork::GenFor { names, exprs, body } => {
                for e in &exprs {
                    self.expr(e);
                }
                self.scopes.push(HashMap::new());
                let vs: Vec<Var> = names.iter().map(|n| self.declare(n, "for")).collect();
                if let Kind::GenFor(st) = &mut *s.km() {
                    st.vars = Some(vs);
                }
                self.block(&body, true);
                self.scopes.pop();
            }
            StatWork::FunctionStat { target, func } => {
                if matches!(&*target.k(), Kind::Name { .. }) {
                    self.ref_(&target, true);
                } else {
                    self.expr(&target);
                }
                self.function(&func);
            }
            StatWork::LocalFunction { name, func } => {
                let v = self.declare(&name, "local");
                if let Kind::LocalFunction(st) = &mut *s.km() {
                    st.vars = Some(vec![v]);
                }
                self.function(&func);
            }
            StatWork::Return(exprs) => {
                for e in &exprs {
                    self.expr(e);
                }
            }
            StatWork::Nothing => {}
        }
    }

    pub fn expr(&mut self, e: &Node) {
        enum ExprWork {
            Name,
            Function(Node),
            Table(Vec<(bool, Option<Node>, Node)>),
            BinOp {
                left: Node,
                right: Node,
            },
            UnOp(Node),
            Index {
                obj: Node,
                key: Node,
            },
            Call {
                func: Node,
                args: Vec<Node>,
            },
            Method {
                obj: Node,
                args: Vec<Node>,
            },
            Paren(Node),
            IfExpr {
                conds: Vec<Node>,
                values: Vec<Node>,
                orelse: Node,
            },
            Ignore,
        }

        let work = match &*e.k() {
            Kind::Name { .. } => ExprWork::Name,
            Kind::Function(_) => ExprWork::Function(e.clone()),
            Kind::Table(fields) => ExprWork::Table(
                fields
                    .iter()
                    .map(|crate::syntax::ast::Field(kind, k, v)| {
                        (
                            *kind == crate::syntax::ast::FieldKind::Expr,
                            k.clone(),
                            v.clone(),
                        )
                    })
                    .collect(),
            ),
            Kind::BinOp { left, right, .. } => ExprWork::BinOp {
                left: left.clone(),
                right: right.clone(),
            },
            Kind::UnOp { operand, .. } => ExprWork::UnOp(operand.clone()),
            Kind::Index { obj, key } => ExprWork::Index {
                obj: obj.clone(),
                key: key.clone(),
            },
            Kind::Call { func, args } => ExprWork::Call {
                func: func.clone(),
                args: args.as_ref().clone(),
            },
            Kind::Method(d) => ExprWork::Method {
                obj: d.obj.clone(),
                args: d.args.clone(),
            },
            Kind::Paren { expr } => ExprWork::Paren(expr.clone()),
            Kind::IfExpr(d) => ExprWork::IfExpr {
                conds: d.conds.clone(),
                values: d.values.clone(),
                orelse: d.orelse.clone(),
            },
            _ => ExprWork::Ignore,
        };

        match work {
            ExprWork::Name => self.ref_(e, false),
            ExprWork::Function(f) => self.function(&f),
            ExprWork::Table(fields) => {
                for (is_expr, k, v) in fields {
                    if is_expr {
                        if let Some(k) = &k {
                            self.expr(k);
                        }
                    }
                    self.expr(&v);
                }
            }
            ExprWork::BinOp { left, right } => {
                self.expr(&left);
                self.expr(&right);
            }
            ExprWork::UnOp(operand) => self.expr(&operand),
            ExprWork::Index { obj, key } => {
                self.expr(&obj);
                self.expr(&key);
            }
            ExprWork::Call { func, args } => {
                self.expr(&func);
                for a in &args {
                    self.expr(a);
                }
            }
            ExprWork::Method { obj, args } => {
                self.expr(&obj);
                for a in &args {
                    self.expr(a);
                }
            }
            ExprWork::Paren(inner) => self.expr(&inner),
            ExprWork::IfExpr {
                conds,
                values,
                orelse,
            } => {
                for (c, v) in conds.iter().zip(values.iter()) {
                    self.expr(c);
                    self.expr(v);
                }
                self.expr(&orelse);
            }
            ExprWork::Ignore => {}
        }
    }

    pub fn function(&mut self, f: &Node) {
        let (params, body) = match &*f.k() {
            Kind::Function(fd) => (fd.params.clone(), fd.body.clone()),
            _ => panic!("scope.resolve: function() expects a Function node"),
        };
        self.funcs.push(f.clone());
        self.scopes.push(HashMap::new());
        let pvars: Vec<Var> = params.iter().map(|p| self.declare(p, "param")).collect();
        if let Kind::Function(fd) = &mut *f.km() {
            fd.pvars = Some(pvars);
        }
        self.block(&body, false);
        self.scopes.pop();
        self.funcs.pop();
    }
}

impl Default for Resolver {
    fn default() -> Resolver {
        Resolver::new()
    }
}

pub fn resolve(stats: &[Node]) -> Vec<Var> {
    let mut r = _Resolver::new();
    r.scopes.push(HashMap::new());
    r.block(stats, false);
    r.all_vars
}

// by prostone
