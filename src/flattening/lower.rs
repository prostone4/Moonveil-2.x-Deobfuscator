// Made by LeakD

use crate::common::error::{MvError, Res};
use crate::ir::cfg::{block, Block, Term, CFG};
use crate::syntax::ast::*;

pub struct Lowerer {
    pub loop_stack: Vec<(Block, Block)>,
}

impl Default for Lowerer {
    fn default() -> Self {
        Lowerer::new()
    }
}

impl Lowerer {
    pub fn new() -> Lowerer {
        Lowerer {
            loop_stack: Vec::new(),
        }
    }

    pub fn lower_function(&mut self, func: &Node) -> Res<CFG> {
        let entry = block(Vec::new());
        let body = match &*func.k() {
            Kind::Function(f) => f.body.clone(),
            _ => Vec::new(),
        };
        let end = self.block(&body, Some(entry.clone()))?;
        if let Some(end) = end {
            if end.borrow().term.is_none() {
                end.borrow_mut().term = Some(Term::Exit);
            }
        }
        let mut cfg = CFG::new(entry);
        cfg.func = Some(func.id);
        Ok(cfg)
    }

    pub fn block(&mut self, stats: &[Node], cur: Option<Block>) -> Res<Option<Block>> {
        let mut cur = cur;
        for s in stats {
            if cur.is_none() {
                break;
            }
            cur = self.stat(s, cur.unwrap())?;
        }
        Ok(cur)
    }

    pub fn stat(&mut self, s: &Node, cur: Block) -> Res<Option<Block>> {
        let k = s.k();
        match &*k {
            Kind::If(st) => {
                let join = block(Vec::new());
                let mut cur = cur;
                for (c, b) in st.tests.iter().zip(st.blocks.iter()) {
                    let tb = block(Vec::new());
                    let fb = block(Vec::new());
                    cur.borrow_mut().term = Some(Term::Cond(c.clone(), tb.clone(), fb.clone()));
                    if let Some(e) = self.block(b, Some(tb))? {
                        e.borrow_mut().term = Some(Term::Jump(join.clone()));
                    }
                    cur = fb;
                }
                if let Some(orelse) = &st.orelse {
                    if let Some(e) = self.block(orelse, Some(cur.clone()))? {
                        e.borrow_mut().term = Some(Term::Jump(join.clone()));
                    }
                } else {
                    cur.borrow_mut().term = Some(Term::Jump(join.clone()));
                }
                Ok(Some(join))
            }
            Kind::While { cond, body } => {
                let head = block(Vec::new());
                let bodyb = block(Vec::new());
                let after = block(Vec::new());
                cur.borrow_mut().term = Some(Term::Jump(head.clone()));
                head.borrow_mut().term =
                    Some(Term::Cond(cond.clone(), bodyb.clone(), after.clone()));
                self.loop_stack.push((head.clone(), after.clone()));
                let e = self.block(body, Some(bodyb.clone()))?;
                self.loop_stack.pop();
                if let Some(e) = e {
                    e.borrow_mut().term = Some(Term::Jump(head.clone()));
                }
                Ok(Some(after))
            }
            Kind::Repeat { body, cond } => {
                let bodyb = block(Vec::new());
                let check = block(Vec::new());
                let after = block(Vec::new());
                cur.borrow_mut().term = Some(Term::Jump(bodyb.clone()));
                self.loop_stack.push((check.clone(), after.clone()));
                let e = self.block(body, Some(bodyb.clone()))?;
                self.loop_stack.pop();
                if let Some(e) = e {
                    e.borrow_mut().term = Some(Term::Jump(check.clone()));
                }
                check.borrow_mut().term = Some(Term::Cond(cond.clone(), after.clone(), bodyb));
                Ok(Some(after))
            }
            Kind::Do { body } => self.block(body, Some(cur)),
            Kind::Return { exprs } => {
                cur.borrow_mut().term = Some(Term::Ret(exprs.clone()));
                Ok(None)
            }
            Kind::Break => {
                let target = match self.loop_stack.last() {
                    Some((_, a)) => a.clone(),
                    None => return Err(MvError::Lower("break outside loop".into())),
                };
                cur.borrow_mut().term = Some(Term::Jump(target));
                Ok(None)
            }
            Kind::Continue => {
                let target = match self.loop_stack.last() {
                    Some((h, _)) => h.clone(),
                    None => return Err(MvError::Lower("continue outside loop".into())),
                };
                cur.borrow_mut().term = Some(Term::Jump(target));
                Ok(None)
            }
            Kind::NumFor(_) | Kind::GenFor(_) => {
                Err(MvError::Lower("native for loop in protected code".into()))
            }
            _ => {
                cur.borrow_mut().stats.push(s.clone());
                Ok(Some(cur))
            }
        }
    }
}

pub fn lower(func: &Node) -> Res<CFG> {
    let mut cfg = Lowerer::new().lower_function(func)?;
    cfg.simplify();
    Ok(cfg)
}

// by prostone
