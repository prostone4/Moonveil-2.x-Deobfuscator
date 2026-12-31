// leakd.fr

use std::cell::RefCell;
use std::rc::Rc;

use crate::decompile::decomp::function_with_pvars;
use crate::syntax::ast::*;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::var::{same_var, v, var_id, Var};
use crate::loading::loader::Sample;
use crate::vm::value::{cell_get, Cell, HTable, PyKey, Value};

fn value_i64(vv: &Value) -> Option<i64> {
    match vv {
        Value::Num(Num::Int(i)) => Some((*i).to_i128() as i64),
        Value::Num(Num::Float(f)) if f.fract() == 0.0 => Some(*f as i64),
        _ => None,
    }
}

fn hget(t: &Rc<RefCell<HTable>>, k: &Value) -> Option<Value> {
    t.borrow().hash.get(&PyKey::from_value(k)).cloned()
}

fn var_is(node_var: &Option<Var>, boxvar: &Option<Var>) -> bool {
    match (node_var, boxvar) {
        (None, None) => true,
        (Some(a), Some(b)) => same_var(a, b),
        _ => false,
    }
}

fn descriptor_parts(e: &Node, boxvar: &Option<Var>) -> Option<(i64, Value, Value)> {
    let k = e.k();
    let (outer_obj, outer_key) = match &*k {
        Kind::Index { obj, key } => (obj.clone(), key.clone()),
        _ => return None,
    };
    let (b1, k3) = match &*outer_obj.k() {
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
    let (var1, num1) = match &*n1.k() {
        Kind::Name { var, .. } => (var.clone(), ik1.clone()),
        _ => return None,
    };
    let (var2, num2) = match &*n2.k() {
        Kind::Name { var, .. } => (var.clone(), ik2.clone()),
        _ => return None,
    };
    if !var_is(&var1, boxvar) || !var_is(&var2, boxvar) {
        return None;
    }
    let i1 = match &*num1.k() {
        Kind::Number(n) => value_i64(&Value::Num(n.to_num()))?,
        _ => return None,
    };
    let i2 = match &*num2.k() {
        Kind::Number(n) => value_i64(&Value::Num(n.to_num()))?,
        _ => return None,
    };
    if i1 != i2 {
        return None;
    }
    let n3 = match &*k3.k() {
        Kind::Number(n) => n.to_num(),
        _ => return None,
    };
    let nk1 = match &*k1.k() {
        Kind::Number(n) => n.to_num(),
        _ => return None,
    };
    Some((i1, Value::Num(n3), Value::Num(nk1)))
}

fn resolve(boxes: &Option<Value>, box_index: i64, k3: &Value, k1: &Value) -> Res<Node> {
    let boxes_t = match boxes {
        Some(Value::Table(t)) => t.clone(),
        _ => return Err(MvError::Native("missing upvalue list".into())),
    };
    let boxed = match hget(
        &boxes_t,
        &Value::Num(Num::Int(Int128::from_i128(box_index as i128))),
    ) {
        Some(Value::Table(t)) => t,
        _ => return Err(MvError::Native("bad upvalue descriptor".into())),
    };
    let cont = hget(&boxed, k3);
    let key = hget(&boxed, k1);
    match cont {
        Some(Value::RegFile(r)) => {
            let k = match key.as_ref().and_then(value_i64) {
                Some(k) => k,
                None => return Err(MvError::Native("unsupported upvalue container".into())),
            };
            let var = r.borrow_mut().var(k);
            Ok(v(&var))
        }
        Some(Value::VarBox(b)) => Ok(v(&b.borrow().var)),
        other => Err(MvError::Native(format!(
            "unsupported upvalue container {}",
            match other {
                Some(vv) => crate::vm::value::display(&vv),
                None => "nil".to_string(),
            }
        ))),
    }
}

pub fn convert_native(sample: &Sample, clo: &Value, elem_index: i64) -> Res<Node> {
    let el = match sample.elements.get((elem_index - 1).max(0) as usize) {
        Some(e) => e.clone(),
        None => return Err(MvError::Native(format!("missing element {}", elem_index))),
    };
    let (inner, pv) = {
        let k = el.k();
        let f = match &*k {
            Kind::Function(f) => f,
            _ => return Err(MvError::Native("bad element".into())),
        };
        let inner = match f.body.first() {
            Some(first) => match &*first.k() {
                Kind::Return { exprs } if !exprs.is_empty() => exprs[0].clone(),
                _ => return Err(MvError::Native("bad element".into())),
            },
            None => return Err(MvError::Native("bad element".into())),
        };
        (inner, f.pvars.clone().unwrap_or_default())
    };
    let objvar = pv.first().cloned();
    let boxvar = pv.get(1).cloned();

    let (clo_func, clo_env) = match clo {
        Value::Closure(c) => (c.func.clone(), c.env.clone()),
        _ => return Err(MvError::Native("native closure expected".into())),
    };
    let mut boxcell: Option<Cell> = None;
    if let Some(bv) = &boxvar {
        boxcell = clo_env.get(&var_id(bv)).cloned();
    }
    if boxcell.is_none() && !Rc::ptr_eq(&clo_func, &inner) {
        let old = match &*clo_func.k() {
            Kind::Function(f) => f.pvars.clone().unwrap_or_default(),
            _ => Vec::new(),
        };
        if old.len() > 1 {
            boxcell = clo_env.get(&var_id(&old[1])).cloned();
        }
    }
    let boxes: Option<Value> = boxcell.as_ref().map(cell_get);

    let body: Vec<Node> = {
        let k = inner.k();
        match &*k {
            Kind::Function(f) => f.body.iter().map(fresh_copy).collect(),
            _ => Vec::new(),
        }
    };
    let (params, is_vararg, ipvars) = {
        let k = inner.k();
        match &*k {
            Kind::Function(f) => (
                f.params.clone(),
                f.is_vararg,
                f.pvars.clone().unwrap_or_default(),
            ),
            _ => (Vec::new(), false, Vec::new()),
        }
    };

    let mut err: Option<MvError> = None;
    {
        let mut match_fn = |e: &Node| -> Option<Node> {
            if err.is_some() {
                return None;
            }
            match descriptor_parts(e, &boxvar) {
                Some((idx, k3, k1)) => match resolve(&boxes, idx, &k3, &k1) {
                    Ok(n) => Some(n),
                    Err(e) => {
                        err = Some(e);
                        None
                    }
                },
                None => None,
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
            let is_obj = objvar.as_ref().map(|o| same_var(vv, o)).unwrap_or(false);
            let is_box = boxvar.as_ref().map(|b| same_var(vv, b)).unwrap_or(false);
            if is_obj || is_box {
                return Err(MvError::Native(
                    "runtime object used inside a native function".into(),
                ));
            }
        }
    }
    Ok(function_with_pvars(params, is_vararg, body, None, ipvars))
}

// leakd.fr - by prostone
