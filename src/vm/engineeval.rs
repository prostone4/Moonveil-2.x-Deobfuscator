// Made by LeakD

use std::cell::RefCell;
use std::rc::Rc;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::ir::var::{v, var_id};
use crate::syntax::ast::*;
use crate::vm::engine::*;
use crate::vm::luaeval::{self, lua_tonumber, truthy};
use crate::vm::value::*;

impl Engine {
    pub fn rawget(&mut self, t: &Value, k: &Value) -> Res<Value> {
        if let Value::Table(tab) = t {
            let b = tab.borrow();
            if let Some(x) = b.hash.get(&PyKey::from_value(k)) {
                if !x.is_nil() {
                    return Ok(x.clone());
                }
            }
            if b.multi_tail.is_some() && matches!(k, Value::Num(_)) {
                if let Some(x) = multi_tail_get(&b, k) {
                    return Ok(x);
                }
            }
            return Ok(Value::Nil);
        }
        Err(MvError::Unsupported(format!("rawget on {}", display(t))))
    }

    pub fn index(&mut self, o: &Value, k: &Value) -> Res<Value> {
        if self.index_hook_active {
            if let HookRet::Val(x) = self.index_hook_dispatch(o, k)? {
                return Ok(x);
            }
        }
        let mut kk = k.clone();
        if matches!(&kk, Value::SymMulti(_)) {
            let e = self.to_ir(&kk)?;
            kk = new_sym(e);
        }
        match o {
            Value::Table(t) => {
                let (tag, escaped) = {
                    let b = t.borrow();
                    (b.tag.clone(), b.escaped.clone())
                };
                if matches!(kk, Value::Sym(_)) {
                    if tag
                        .as_deref()
                        .map(|x| x.starts_with("LIB:"))
                        .unwrap_or(false)
                    {
                        return Err(MvError::Unsupported(
                            "symbolic key into library table".into(),
                        ));
                    }
                    return Err(MvError::Unsupported(
                        "symbolic key into concrete table".into(),
                    ));
                }
                if tag
                    .as_deref()
                    .map(|x| x.starts_with("LIB:"))
                    .unwrap_or(false)
                {
                    return self.lib_index(t, &kk);
                }
                if let Some(esc) = escaped {
                    let idx = self.to_ir(&kk)?;
                    return self.mat(Index(esc, idx));
                }
                {
                    let b = t.borrow();
                    if let Some(x) = b.hash.get(&PyKey::from_value(&kk)) {
                        if !x.is_nil() {
                            return Ok(x.clone());
                        }
                    }
                    if b.multi_tail.is_some() && matches!(kk, Value::Num(_)) {
                        if let Some(x) = multi_tail_get(&b, &kk) {
                            return Ok(x);
                        }
                    }
                    if let Some(meta) = b.meta.clone() {
                        drop(b);
                        let h = self.rawget(&meta, &Value::Str(Rc::from("__index")))?;
                        if !h.is_nil() {
                            if matches!(h, Value::Func(_) | Value::Closure(_)) {
                                let vals = self.call(h, vec![o.clone(), kk.clone()])?;
                                return Ok(first_value(&vals));
                            }
                            return self.index(&h, &kk);
                        }
                    }
                }
                Ok(Value::Nil)
            }
            Value::RegFile(rf) => {
                let kk = norm_key(&kk);
                let mut r = rf.borrow_mut();
                r.get(self, &kk)
            }
            Value::VarBox(b) => {
                let var = b.borrow().var.clone();
                Ok(new_sym(v(&var)))
            }
            Value::Sym(_) => {
                let a = self.to_ir(o)?;
                let b = self.to_ir(&kk)?;
                self.mat(Index(a, b))
            }
            Value::Str(_) => {
                let lib = match &self.globals {
                    Value::Table(g) => g
                        .borrow()
                        .hash
                        .get(&PyKey::Str(Rc::from("string")))
                        .cloned(),
                    _ => None,
                };
                match lib {
                    Some(l) => self.index(&l, &kk),
                    None => Err(MvError::Unsupported("string library missing".into())),
                }
            }
            _ => Err(MvError::Lua(Value::Str(Rc::from(format!(
                "attempt to index a {} value",
                lua_type(o).unwrap_or("nil")
            ))))),
        }
    }

    pub fn canon_for_suffix(&self, suffix: &str) -> Option<String> {
        if let Value::Table(g) = &self.globals {
            let entries: Vec<(PyKey, Value)> = g.borrow().hash.items();
            for (k, val) in entries {
                if let (PyKey::Str(name), Value::Table(t)) = (k, val) {
                    let has = match t.borrow().hash.get(&PyKey::Str(Rc::from(suffix))) {
                        Some(v) => !v.is_nil(),
                        None => false,
                    };
                    if has {
                        return Some(name.to_string());
                    }
                }
            }
        }
        None
    }

    pub fn lib_canon(&mut self, o: &Rc<RefCell<HTable>>) -> Option<String> {
        if !self.new_vm {
            return None;
        }
        let id = oid(&Value::Table(o.clone()));
        if let Some(n) = self.lib_names.get(&id) {
            return if n.is_empty() { None } else { Some(n.clone()) };
        }
        let mut n = String::new();
        let tag = o.borrow().tag.clone();
        if let Some(tag) = &tag {
            if tag.starts_with("LIB:") {
                let mut best: Option<String> = None;
                let vals: Vec<Value> = o.borrow().hash.values();
                for val in vals {
                    if let Value::Func(hf) = &val {
                        let (kind, name) = {
                            let b = hf.borrow();
                            (b.kind.clone(), b.name.clone())
                        };
                        if kind == "builtin" {
                            if let Some(name) = name {
                                if let Some((_, suffix)) = name.rsplit_once('.') {
                                    if !suffix.is_empty() && !suffix.starts_with('<') {
                                        best = self.canon_for_suffix(suffix);
                                    }
                                    if best.is_some() {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                if let Some(b) = best {
                    n = b;
                }
            }
        }
        self.lib_names.insert(id, n.clone());
        if n.is_empty() {
            None
        } else {
            Some(n)
        }
    }

    pub fn lib_index(&mut self, o: &Rc<RefCell<HTable>>, k: &Value) -> Res<Value> {
        let tag = o
            .borrow()
            .tag
            .as_deref()
            .map(str::to_string)
            .unwrap_or_default();
        let name = tag[4..].to_string();
        if name == "_G" {
            if let Value::Str(s) = k {
                return self.mat(Name(s, None));
            }
            return Err(MvError::Unsupported("non-string global key".into()));
        }
        if let Some(Value::Table(lib)) = self.globals.get_str(&name) {
            if !Rc::ptr_eq(&lib, o) {
                if let Some(x) = lib.borrow().hash.get(&PyKey::from_value(k)) {
                    if !x.is_nil() {
                        return Ok(x.clone());
                    }
                }
            }
        }
        if let Some(canon) = self.lib_canon(o) {
            if canon != name {
                if let Some(Value::Table(lib)) = self.globals.get_str(&canon) {
                    if !Rc::ptr_eq(&lib, o) {
                        if let Some(x) = lib.borrow().hash.get(&PyKey::from_value(k)) {
                            if !x.is_nil() {
                                return Ok(x.clone());
                            }
                        }
                    }
                }
                let idx = self.to_ir(k)?;
                return self.mat(Index(Name(&canon, None), idx));
            }
        }
        let idx = self.to_ir(k)?;
        self.mat(Index(Name(&name, None), idx))
    }

    pub fn is_shadow_env(&self, o: &HTable) -> bool {
        if o.fresh || o.born != crate::vm::value::BORN_NONE || o.meta.is_none() || o.tag.is_some() {
            return false;
        }
        let meta = o.meta.as_ref().unwrap();
        if let Value::Table(mt) = &**meta {
            let b = mt.borrow();
            let ix = b.hash.get(&PyKey::Str(Rc::from("__index"))).cloned();
            let no_new = b.hash.get(&PyKey::Str(Rc::from("__newindex"))).is_none();
            if let Some(Value::Table(ixt)) = &ix {
                let tag = ixt.borrow().tag.clone();
                return tag.as_deref() == Some("LIB:_G") && no_new && o.hash.is_empty();
            }
        }
        false
    }

    pub fn setindex(&mut self, o: &Value, k: &Value, val: &Value) -> Res<()> {
        let mut kk = k.clone();
        if let Value::SymMulti(_) = &kk {
            kk = new_sym(self.to_ir(&kk)?);
        }
        match o {
            Value::RegFile(rf) => {
                let kk = norm_key(&kk);
                let mut r = rf.borrow_mut();
                r.set(self, &kk, val.clone())
            }
            Value::VarBox(b) => {
                let var = b.borrow().var.clone();
                let e = self.to_ir(val)?;
                self.emit(Assign(vec![v(&var)], vec![e]))
            }
            Value::Table(t) => {
                let (tag, escaped, meta, born) = {
                    let b = t.borrow();
                    (b.tag.clone(), b.escaped.clone(), b.meta.clone(), b.born)
                };
                if let Some(tag) = &tag {
                    if let Some(name) = tag.strip_prefix("LIB:") {
                        if name == "_G" {
                            if let Value::Str(s) = &kk {
                                let e = self.to_ir(val)?;
                                return self.emit(Assign(vec![Name(s, None)], vec![e]));
                            }
                        }
                        return Err(MvError::Unsupported("write into library table".into()));
                    }
                }
                if matches!(kk, Value::Sym(_)) {
                    return Err(MvError::Unsupported(
                        "symbolic key write into concrete table".into(),
                    ));
                }
                if let Some(esc) = escaped {
                    let ke = self.to_ir(&kk)?;
                    let ve = self.to_ir(val)?;
                    return self.emit(Assign(vec![Index(esc, ke)], vec![ve]));
                }
                if meta.is_some()
                    && matches!(kk, Value::Str(_))
                    && self.current_frame.is_some()
                    && self.is_shadow_env(&t.borrow())
                {
                    if let Value::Str(s) = &kk {
                        let e = self.to_ir(val)?;
                        return self.emit(Assign(vec![Name(s, None)], vec![e]));
                    }
                }
                let nk = PyKey::from_value(&kk);
                let obj_id = oid(&self.obj);
                if oid(o) == obj_id && self.protect_obj {
                    if val.is_nil() && self.current_frame.is_some() {
                        return Err(MvError::VmwIpe);
                    }
                    return Ok(());
                }
                let old = t.borrow().hash.get(&nk).cloned();
                let mut newval = val.clone();
                if let Some(Value::RegFile(rf)) = &old {
                    if !matches!(val, Value::RegFile(_)) {
                        let tid = oid(o);
                        let info = self.desc_info.get(&tid).cloned();
                        if let Some((irf, kreg)) = info {
                            if Rc::ptr_eq(&irf, rf) {
                                let var = rf.borrow_mut().var(kreg);
                                self.emit(Close(v(&var)))?;
                                newval = Value::VarBox(Rc::new(RefCell::new(VarBox { var })));
                            }
                        }
                    }
                }
                if self.journal.is_some() && born != self.gen {
                    if let Some(j) = self.journal.as_mut() {
                        j.push((t.clone(), nk.clone(), old.clone()));
                    }
                }
                if newval.is_nil() {
                    if t.borrow().hash.contains(&nk) {
                        t.borrow_mut().hash.set(nk.clone(), Value::Nil);
                    }
                } else {
                    t.borrow_mut().hash.set(nk.clone(), newval.clone());
                }
                let tid = oid(o);
                if matches!(newval, Value::RegFile(_)) {
                    if !self.rf_tables.contains(&tid) {
                        self.rf_tables.insert(tid);
                        self.desc_keep.push(Value::Table(t.clone()));
                    }
                    if !self.desc_info.contains_key(&tid) {
                        self.note_desc_pub(t);
                    }
                } else if let Value::Num(Num::Int(_)) = newval {
                    if self.rf_tables.contains(&tid) && !self.desc_info.contains_key(&tid) {
                        self.note_desc_pub(t);
                    }
                }
                Ok(())
            }
            Value::Sym(_) | Value::SymMulti(_) => {
                let oe = self.to_ir(o)?;
                let ke = self.to_ir(&kk)?;
                let ve = self.to_ir(val)?;
                self.emit(Assign(vec![Index(oe, ke)], vec![ve]))
            }
            _ => Err(MvError::Lua(Value::Str(Rc::from(format!(
                "attempt to index a {} value",
                lua_type(o).unwrap_or("nil")
            ))))),
        }
    }

    pub fn note_desc_pub(&mut self, t: &Rc<RefCell<HTable>>) {
        let items: Vec<(PyKey, Value)> = t.borrow().hash.items();
        let mut rf: Option<Rc<RefCell<RegFile>>> = None;
        let mut ints: Vec<i64> = Vec::new();
        for (_k, val) in items {
            if let Value::RegFile(r) = val {
                rf = Some(r.clone());
            } else if let Value::Num(Num::Int(i)) = val {
                ints.push((i).to_i128() as i64);
            }
        }
        if let (Some(rf), true) = (rf, ints.len() == 1) {
            let id = oid(&Value::Table(t.clone()));
            self.desc_info.insert(id, (rf, ints[0]));
            self.desc_keep.push(Value::Table(t.clone()));
        }
    }

    pub fn binop(&mut self, op: &str, a: &Value, b: &Value) -> Res<Value> {
        if let Some(ts) = &self.type_syms {
            if op == "==" || op == "~=" {
                if let Value::Str(bstr) = b {
                    if bstr.as_ref() == "function" || bstr.as_ref() == "number" {
                        if let Some(x) = ts.get(&oid(a)) {
                            if same_obj(x, a) {
                                return Ok(Value::Bool(op == "=="));
                            }
                        }
                    }
                }
                if let Value::Str(astr) = a {
                    if astr.as_ref() == "function" || astr.as_ref() == "number" {
                        if let Some(x) = ts.get(&oid(b)) {
                            if same_obj(x, b) {
                                return Ok(Value::Bool(op == "=="));
                            }
                        }
                    }
                }
            }
        }
        let plain = is_plain(a) && is_plain(b);
        let mut av = a.clone();
        let mut bv = b.clone();
        if !plain {
            if let Value::SymMulti(_) = av {
                av = new_sym(self.to_ir(&av)?);
            }
            if let Value::SymMulti(_) = bv {
                bv = new_sym(self.to_ir(&bv)?);
            }
            if matches!(av, Value::Lin(_)) || matches!(bv, Value::Lin(_)) {
                if let Some(r) = lin_binop(op, &av, &bv) {
                    return Ok(r);
                }
                if let Value::Lin(l) = &av {
                    av = new_sym(lin_to_ir(l));
                }
                if let Value::Lin(l) = &bv {
                    bv = new_sym(lin_to_ir(l));
                }
            }
        }
        let sa = matches!(av, Value::Sym(_));
        let sb = matches!(bv, Value::Sym(_));
        if sa || sb {
            let le = self.to_ir(&av)?;
            let re = self.to_ir(&bv)?;
            return self.mat(BinOp(op, le, re));
        }
        match op {
            "+" | "-" | "*" | "/" | "%" | "^" | "//" => {
                if !matches!(av, Value::Num(_)) || !matches!(bv, Value::Num(_)) {
                    if matches!(av, Value::Table(_) | Value::RegFile(_))
                        || matches!(bv, Value::Table(_) | Value::RegFile(_))
                    {
                        return Err(MvError::Unsupported(
                            "arithmetic metamethod on concrete table".into(),
                        ));
                    }
                }
                luaeval::arith(op, &av, &bv).map_err(|_| {
                    MvError::Lua(Value::Str(Rc::from(format!(
                        "invalid operands for {}: {} {}",
                        op,
                        display(&av),
                        display(&bv)
                    ))))
                })
            }
            ".." => luaeval::concat(&av, &bv).map_err(|_| {
                MvError::Lua(Value::Str(Rc::from(format!(
                    "invalid operands for {}: {} {}",
                    op,
                    display(&av),
                    display(&bv)
                ))))
            }),
            "==" => Ok(Value::Bool(raw_equal(&av, &bv))),
            "~=" => Ok(Value::Bool(!raw_equal(&av, &bv))),
            "<" => luaeval::lua_lt(&av, &bv).map(Value::Bool).map_err(|_| {
                MvError::Lua(Value::Str(Rc::from(format!(
                    "invalid operands for {}: {} {}",
                    op,
                    display(&av),
                    display(&bv)
                ))))
            }),
            ">" => luaeval::lua_lt(&bv, &av).map(Value::Bool).map_err(|_| {
                MvError::Lua(Value::Str(Rc::from(format!(
                    "invalid operands for {}: {} {}",
                    op,
                    display(&av),
                    display(&bv)
                ))))
            }),
            "<=" => luaeval::lua_le(&av, &bv).map(Value::Bool).map_err(|_| {
                MvError::Lua(Value::Str(Rc::from(format!(
                    "invalid operands for {}: {} {}",
                    op,
                    display(&av),
                    display(&bv)
                ))))
            }),
            ">=" => luaeval::lua_le(&bv, &av).map(Value::Bool).map_err(|_| {
                MvError::Lua(Value::Str(Rc::from(format!(
                    "invalid operands for {}: {} {}",
                    op,
                    display(&av),
                    display(&bv)
                ))))
            }),
            _ => Err(MvError::Unsupported(format!("binop {}", op))),
        }
    }

    pub fn unop(&mut self, op: &str, a: &Value) -> Res<Value> {
        let mut av = a.clone();
        if let Value::SymMulti(_) = av {
            av = new_sym(self.to_ir(&av)?);
        }
        if let Value::Sym(s) = &av {
            if op == "not" {
                return self.mat(UnOp("not", s.e.clone()));
            }
            return self.mat(UnOp(op, s.e.clone()));
        }
        match op {
            "not" => Ok(Value::Bool(!truthy(&av))),
            "-" => match &av {
                Value::Num(Num::Int(i)) => {
                    if *i == 0 {
                        Ok(Value::Float(-0.0))
                    } else {
                        Ok(Value::Num(Num::Int(-*i)))
                    }
                }
                Value::Num(Num::Float(f)) => Ok(Value::Float(-f)),
                Value::Str(s) => match lua_tonumber(s) {
                    Some(Num::Int(i)) => Ok(Value::Num(Num::Int(-i))),
                    Some(Num::Float(f)) => Ok(Value::Float(-f)),
                    None => Err(MvError::Lua(Value::Str(Rc::from(format!(
                        "attempt to perform arithmetic on a {} value",
                        lua_type(&av).unwrap_or("nil")
                    ))))),
                },
                _ => Err(MvError::Lua(Value::Str(Rc::from(format!(
                    "attempt to perform arithmetic on a {} value",
                    lua_type(&av).unwrap_or("nil")
                ))))),
            },
            "#" => match &av {
                Value::Str(s) => Ok(Value::Num(Num::Int(Int128::from_i128(
                    s.chars().count() as i128
                )))),
                Value::Table(t) => {
                    if t.borrow().multi_tail.is_some() {
                        return Ok(multi_len(&t.borrow()));
                    }
                    Ok(Value::Num(Num::Int(Int128::from_i128(
                        table_len(&t.borrow()) as i128,
                    ))))
                }
                Value::RegFile(_) => Err(MvError::Unsupported("length of register file".into())),
                _ => Err(MvError::Lua(Value::Str(Rc::from(format!(
                    "attempt to get length of a {} value",
                    lua_type(&av).unwrap_or("nil")
                ))))),
            },
            _ => Err(MvError::Unsupported(format!("unop {}", op))),
        }
    }

    pub fn store_values(
        &mut self,
        target: &Value,
        t: i64,
        vals: Vec<Value>,
        _exact: bool,
    ) -> Res<()> {
        for (idx, v) in vals.into_iter().enumerate() {
            let pos = t + idx as i64;
            if let Value::SymMulti(m) = &v {
                match target {
                    Value::RegFile(rf) => {
                        rf.borrow_mut().set_multi(self, pos, m.clone());
                    }
                    Value::Table(tab) => {
                        let (escaped, fresh_tag) = {
                            let b = tab.borrow();
                            (b.escaped.clone(), b.tag.clone())
                        };
                        if escaped.is_none() && fresh_tag.is_none() {
                            let keys: Vec<PyKey> = tab.borrow().hash.keys();
                            for k in keys {
                                if let PyKey::Int(i) = k {
                                    if i as i64 >= pos {
                                        tab.borrow_mut().hash.remove(&k);
                                    }
                                } else if let PyKey::Float(_) = k {
                                    tab.borrow_mut().hash.remove(&k);
                                }
                            }
                            tab.borrow_mut().multi_tail = Some(std::rc::Rc::new((pos, m.clone())));
                        } else if escaped.is_some() {
                            let te = self.to_ir(target)?;
                            self.emit(SetListMulti(
                                te,
                                Number(Num::Int(Int128::from_i128(pos as i128))),
                                multi_expr(m),
                            ))?;
                        } else {
                            return Err(MvError::Unsupported(format!(
                                "storing open list into {}",
                                display(target)
                            )));
                        }
                    }
                    Value::Sym(_) | Value::SymMulti(_) => {
                        let te = self.to_ir(target)?;
                        self.emit(SetListMulti(
                            te,
                            Number(Num::Int(Int128::from_i128(pos as i128))),
                            multi_expr(m),
                        ))?;
                    }
                    _ => {
                        return Err(MvError::Unsupported(format!(
                            "storing open list into {}",
                            display(target)
                        )))
                    }
                }
                return Ok(());
            }
            self.setindex(
                target,
                &Value::Num(Num::Int(Int128::from_i128(pos as i128))),
                &v,
            )?;
        }
        Ok(())
    }

    pub fn regs_range(
        &mut self,
        rf: &Rc<RefCell<RegFile>>,
        i: &Value,
        j: &Value,
    ) -> Res<Vec<Value>> {
        let iv = match i {
            Value::Num(Num::Int(n)) => (*n).to_i128() as i64,
            _ => return Err(MvError::Unsupported("symbolic range start".into())),
        };
        let mut out = Vec::new();
        match j {
            Value::Num(Num::Int(jn)) => {
                for k in iv..=((*jn).to_i128() as i64) {
                    let vv = rf
                        .borrow_mut()
                        .get(self, &Value::Num(Num::Int(Int128::from_i128(k as i128))))?;
                    out.push(vv);
                }
                Ok(out)
            }
            Value::Lin(l) => {
                let base_m = rf.borrow().multi.clone();
                let (base, m) = match base_m {
                    Some(x) => x,
                    None => {
                        return Err(MvError::Unsupported(
                            "open register range without multi value".into(),
                        ))
                    }
                };
                rf.borrow_mut().consumed = true;
                let cnt = lin_count(&m);
                let sub = lin_add(
                    &cnt,
                    &Value::Num(Num::Int(Int128::from_i128(base as i128 - 1))),
                    1,
                );
                let d = lin_add(l, &sub, -1);
                let ok = match d {
                    Value::Num(Num::Int(x)) => x == 0,
                    _ => false,
                };
                if !ok {
                    return Err(MvError::Unsupported(format!(
                        "register range bound mismatch {} vs base {}",
                        display(&Value::Lin(Rc::new((**l).clone()))),
                        base
                    )));
                }
                for k in iv..base {
                    let vv = rf
                        .borrow_mut()
                        .get(self, &Value::Num(Num::Int(Int128::from_i128(k as i128))))?;
                    out.push(vv);
                }
                let off = m.offset + std::cmp::max(0, iv - base);
                out.push(Value::SymMulti(Rc::new(SymMulti {
                    var: m.var.clone(),
                    offset: off,
                })));
                Ok(out)
            }
            _ => Err(MvError::Unsupported(format!(
                "symbolic register range end {}",
                display(j)
            ))),
        }
    }
}

// by prostone

fn norm_key(v: &Value) -> Value {
    match v {
        Value::Num(Num::Float(f)) if f.fract() == 0.0 && f.is_finite() && f.abs() < 1.7e38 => {
            Value::Num(Num::Int(Int128::from_i128(*f as i128)))
        }
        other => other.clone(),
    }
}

impl RegFile {
    pub fn get(&mut self, eng: &mut Engine, k: &Value) -> Res<Value> {
        let ki = match k {
            Value::Num(Num::Int(i)) => (*i).to_i128() as i64,
            _ => {
                return Err(MvError::Unsupported(format!(
                    "symbolic register index {}",
                    display(k)
                )))
            }
        };
        let in_frame = match (&eng.current_frame, &self.frame) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        };
        if in_frame {
            if let Some(vv) = self.cur.get(&ki).cloned() {
                if let Value::Sym(s) = &vv {
                    let matches_var = match &*s.e.k() {
                        Kind::Name { var: Some(var), .. } => self
                            .vars
                            .get(&ki)
                            .map(|w| var_id(w) == var_id(var))
                            .unwrap_or(false),
                        _ => false,
                    };
                    if matches_var {
                        return self.track(eng, ki);
                    }
                }
                return Ok(vv);
            }
            let new_multi = self
                .multi
                .as_ref()
                .map(|(_, m)| {
                    self.multi_created.contains_key(&var_id(&m.var))
                        && ki >= self.multi_created[&var_id(&m.var)]
                })
                .unwrap_or(false);
            if eng.new_vm && self.use_hints && !new_multi {
                if let Some(kv) = self.known.get(&ki).cloned() {
                    if is_plain(&kv) {
                        return Ok(kv);
                    }
                }
            }
            if let Some((base, m)) = self.multi.clone() {
                if ki >= base {
                    return Ok(new_sym(SelectN(m.var.clone(), m.offset + (ki - base) + 1)));
                }
            }
            if self.use_hints {
                if let Some(kv) = self.known.get(&ki).cloned() {
                    if is_plain(&kv) && !(eng.new_vm && new_multi) {
                        return Ok(kv);
                    }
                }
            }
            return self.track(eng, ki);
        }
        let var = self.var(ki);
        Ok(new_sym(v(&var)))
    }

    fn track(&mut self, eng: &mut Engine, k: i64) -> Res<Value> {
        let var = self.var(k);
        let node = v(&var);
        if !self.reads.contains_key(&k) {
            eng.ir.push(IrItem::Snap(None));
            let snap = eng.ir.len() - 1;
            let temp = eng.new_temp("old");
            self.reads.insert(
                k,
                ReadState {
                    snap,
                    nodes: Vec::new(),
                    temp,
                },
            );
        }
        let st = self.reads.get_mut(&k).unwrap();
        st.nodes.push(node.clone());
        Ok(new_sym(node))
    }

    fn snapshot(&mut self, eng: &mut Engine, k: i64) {
        let st = match self.reads.remove(&k) {
            Some(s) => s,
            None => return,
        };
        let var = self.var(k);
        let assign = Assign(vec![v(&st.temp)], vec![v(&var)]);
        if st.snap < eng.ir.len() {
            if let IrItem::Snap(slot) = &mut eng.ir[st.snap] {
                *slot = Some(assign);
            } else {
                eng.ir[st.snap] = IrItem::Snap(Some(assign));
            }
        }
        for n in &st.nodes {
            if let Kind::Name { name, var: nv } = &mut *n.km() {
                *nv = Some(st.temp.clone());
                *name = crate::ir::var::var_name(&st.temp).into();
            }
        }
    }

    pub fn set(&mut self, eng: &mut Engine, k: &Value, val: Value) -> Res<()> {
        let ki = match k {
            Value::Num(Num::Int(i)) => (*i).to_i128() as i64,
            _ => {
                return Err(MvError::Unsupported(format!(
                    "symbolic register index {}",
                    display(k)
                )))
            }
        };
        let var = self.var(ki);
        let in_frame = match (&eng.current_frame, &self.frame) {
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        };
        let pending = if in_frame && eng.new_vm {
            match &self.multi {
                Some((base, m)) if ki >= *base => Some((*base, m.clone())),
                _ => None,
            }
        } else {
            None
        };
        if in_frame {
            self.snapshot(eng, ki);
            let entry = match &val {
                Value::Nil | Value::Bool(_) | Value::Num(_) | Value::Str(_) => {
                    WriteVal::Val(val.clone())
                }
                Value::Sym(_) => WriteVal::Val(val.clone()),
                _ => WriteVal::NonConst,
            };
            self.written.push(WriteEntry::Reg(ki, entry));
        }
        if let Value::Table(t) = &val {
            let (fresh, escaped, tag) = {
                let b = t.borrow();
                (b.fresh, b.escaped.clone(), b.tag.clone())
            };
            if fresh && escaped.is_none() && tag.is_none() {
                eng.materialize_table(t, Some(var.clone()))?;
                if in_frame {
                    if let Some((base, _)) = &self.multi {
                        if ki >= *base && pending.is_none() {
                            self.multi = None;
                        }
                    }
                    self.cur.insert(ki, new_sym(v(&var)));
                    self.patch_open_result(eng, ki, &var, &pending)?;
                }
                return Ok(());
            }
        }
        let e = eng.to_ir(&val)?;
        if !in_frame {
            eng.emit(Assign(vec![v(&var)], vec![e]))?;
            return Ok(());
        }
        if let Some((base, _)) = &self.multi {
            if ki >= *base && pending.is_none() {
                self.multi = None;
            }
        }
        if let Kind::Name { var: Some(vr), .. } = &*e.k() {
            if var_id(vr) == var_id(&var) {
                self.cur.insert(ki, new_sym(v(&var)));
                return Ok(());
            }
        }
        eng.emit(Assign(vec![v(&var)], vec![e]))?;
        self.cur.insert(ki, new_sym(v(&var)));
        self.patch_open_result(eng, ki, &var, &pending)?;
        Ok(())
    }

    fn patch_open_result(
        &mut self,
        eng: &mut Engine,
        k: i64,
        var: &crate::ir::var::Var,
        pending: &Option<(i64, Rc<SymMulti>)>,
    ) -> Res<()> {
        if let Some((base, values)) = pending {
            let index = values.offset + k - base + 1;
            let target = Index(
                v(&values.var),
                Number(Num::Int(Int128::from_i128(index as i128))),
            );
            eng.emit(Assign(vec![target], vec![v(var)]))?;
        }
        Ok(())
    }

    pub fn set_multi(&mut self, eng: &mut Engine, base: i64, m: Rc<SymMulti>) {
        let cur_keys: Vec<i64> = self.cur.keys().cloned().collect();
        for k in cur_keys {
            if k >= base {
                self.cur.remove(&k);
            }
        }
        let read_keys: Vec<i64> = self.reads.keys().cloned().collect();
        for k in read_keys {
            if k >= base {
                self.snapshot(eng, k);
            }
        }
        self.written.push(WriteEntry::Multi(base));
        self.multi_created.insert(var_id(&m.var), base);
        self.multi = Some((base, m));
        self.consumed = false;
    }
}

// Powered by LeakD
