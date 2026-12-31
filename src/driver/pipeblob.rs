// Coded by prostone

use std::collections::HashMap;

use crate::common::error::{MvError, Res};
use crate::common::py::Int128;
use crate::common::py::Num;
use crate::syntax::ast::*;
use crate::syntax::parser::{self, Tk, Tv};
use crate::vm::runtime::{deser, run_luau, SerVal, SERIALIZE_LUA};

use crate::driver::pipeline::{deobfuscate_file, Log, MAX_BLOB_DEPTH};

const BLOB_STOP: &str = "__MV_BLOB_STOP__";

#[derive(Clone)]
pub enum BVal {
    Nil,
    Bool(bool),
    Num(Num),
    Str(String),
    Opaque,
    Table(Vec<(BVal, BVal)>),
}

impl BVal {
    fn is_scalar(&self) -> bool {
        matches!(
            self,
            BVal::Nil | BVal::Bool(_) | BVal::Num(_) | BVal::Str(_)
        )
    }

    fn key_eq(&self, k: &BVal) -> bool {
        match (self, k) {
            (BVal::Nil, BVal::Nil) => true,
            (BVal::Bool(a), BVal::Bool(b)) => a == b,
            (BVal::Num(a), BVal::Num(b)) => a.as_f64() == b.as_f64(),
            (BVal::Str(a), BVal::Str(b)) => a == b,
            _ => false,
        }
    }
}

fn ser_to_bval(s: SerVal) -> BVal {
    match s {
        SerVal::Nil => BVal::Nil,
        SerVal::Bool(b) => BVal::Bool(b),
        SerVal::Int(i) => BVal::Num(Num::Int(Int128::from_i128(i))),
        SerVal::Float(f) => BVal::Num(Num::Float(f)),
        SerVal::Str(s) => BVal::Str(s),
        SerVal::Opaque(_) => BVal::Opaque,
    }
}

fn bval_key_from_tok(tv: &Tv) -> Option<BVal> {
    match tv {
        Tv::Str(s) => Some(BVal::Str(s.clone())),
        Tv::Num(n) => Some(BVal::Num(*n)),
        _ => None,
    }
}

fn find_key<'a>(t: &'a [(BVal, BVal)], k: &BVal) -> Option<&'a BVal> {
    t.iter().find(|(kk, _)| kk.key_eq(k)).map(|(_, v)| v)
}

const BLOB_ARGS_LUA: &str = r##"
print("__MVCAP")
print(__ser(__out))
if __args then
    print("A" .. __args.n)
    for __i = 1, __args.n do
        local __v = __args[__i]
        if type(__v) == "table" then
            local __n = 0
            for _ in pairs(__v) do __n = __n + 1 end
            print("T" .. __n)
            for __k, __x in pairs(__v) do print(__ser(__k) .. " " .. __ser(__x)) end
        else
            print(__ser(__v))
        end
    end
end
"##;

pub fn read_blob_args(out: &str) -> (Option<String>, Option<Vec<BVal>>) {
    let lines: Vec<&str> = out.split('\n').map(|l| l.trim()).collect();
    let idx = match lines.iter().rposition(|l| *l == "__MVCAP") {
        Some(i) => i,
        None => return (None, None),
    };
    let mut it = lines[idx + 1..].iter();
    let tok = match it.next() {
        Some(t) => *t,
        None => return (None, None),
    };
    if !tok.starts_with('S') {
        return (None, None);
    }
    let src = match deser(tok) {
        SerVal::Str(s) => s,
        _ => return (None, None),
    };
    let tok = match it.next() {
        Some(t) => *t,
        None => return (src.into(), None),
    };
    if !tok.starts_with('A') {
        return (Some(src), None);
    }
    let count: usize = match tok[1..].parse() {
        Ok(n) => n,
        Err(_) => return (Some(src), None),
    };
    let mut vals: Vec<BVal> = Vec::new();
    for _ in 0..count {
        let tok = match it.next() {
            Some(t) => *t,
            None => return (Some(src), None),
        };
        if let Some(rest) = tok.strip_prefix('T') {
            let n: usize = match rest.parse() {
                Ok(n) => n,
                Err(_) => return (Some(src), None),
            };
            let mut t: Vec<(BVal, BVal)> = Vec::new();
            for _ in 0..n {
                let line = match it.next() {
                    Some(l) => *l,
                    None => return (Some(src), None),
                };
                let mut parts = line.splitn(2, ' ');
                let (k, v) = match (parts.next(), parts.next()) {
                    (Some(k), Some(v)) => (k, v),
                    _ => return (Some(src), None),
                };
                t.push((ser_to_bval(deser(k)), ser_to_bval(deser(v))));
            }
            vals.push(BVal::Table(t));
        } else {
            vals.push(ser_to_bval(deser(tok)));
        }
    }
    for v in &vals {
        match v {
            BVal::Table(t) => {
                for (k, x) in t {
                    if !k.is_scalar() || !x.is_scalar() {
                        return (Some(src), None);
                    }
                }
            }
            other => {
                if !other.is_scalar() {
                    return (Some(src), None);
                }
            }
        }
    }
    (Some(src), Some(vals))
}

pub fn lua_literal(v: &BVal) -> String {
    match v {
        BVal::Nil => "nil".to_string(),
        BVal::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        BVal::Num(n) => crate::common::py::format_number(n),
        BVal::Str(s) => {
            let mut out = String::from("\"");
            for ch in s.chars() {
                let o = ch as u32;
                if ch == '"' || ch == '\\' {
                    out.push('\\');
                    out.push(ch);
                } else if (32..127).contains(&o) {
                    out.push(ch);
                } else {
                    out.push_str(&format!("\\{:03}", o));
                }
            }
            out.push('"');
            out
        }
        _ => "nil".to_string(),
    }
}

fn const_node_of(v: &BVal) -> Node {
    match v {
        BVal::Nil => Nil(),
        BVal::Bool(true) => TrueE(),
        BVal::Bool(false) => FalseE(),
        BVal::Num(n) => Number(*n),
        BVal::Str(s) => String(s),
        _ => Nil(),
    }
}

#[derive(Clone)]
struct TTok {
    kind: Tk,
    tv: Tv,
    pos: usize,
}

fn tokenize_chars(src: &str) -> Option<Vec<TTok>> {
    let toks = parser::tokenize(src).ok()?;
    let mut out = Vec::with_capacity(toks.len());
    let mut last_byte = 0usize;
    let mut last_char = 0usize;
    for t in toks {
        let mut chars = src[..last_byte.min(src.len())].chars().count();
        if t.pos >= last_byte {
            chars = last_char + src[last_byte..t.pos].chars().count();
        }
        last_byte = t.pos;
        last_char = chars;
        out.push(TTok {
            kind: t.kind,
            tv: t.val,
            pos: chars,
        });
    }
    Some(out)
}

fn tok_is_op(t: &TTok, op: &str) -> bool {
    t.kind == Tk::Op && matches!(&t.tv, Tv::Op(s) if s == op)
}

fn tok_is_kw(t: &TTok, kw: &str) -> bool {
    t.kind == Tk::Kw && matches!(&t.tv, Tv::Kw(s) if s == kw)
}

fn tok_name(t: &TTok) -> Option<&str> {
    match &t.tv {
        Tv::Name(s) => Some(s),
        _ => None,
    }
}

fn as_name_var(n: &Node) -> Option<crate::ir::var::Var> {
    let kk = n.k();
    match &*kk {
        Kind::Name { var: Some(v), .. } => Some(v.clone()),
        _ => None,
    }
}

fn as_call(n: &Node) -> Option<(Node, Vec<Node>)> {
    let kk = n.k();
    match &*kk {
        Kind::Call { func, args } => Some((func.clone(), args.as_ref().clone())),
        _ => None,
    }
}

fn as_binop(n: &Node) -> Option<(String, Node, Node)> {
    let kk = n.k();
    match &*kk {
        Kind::BinOp { op, left, right } => Some(((*op).to_string(), left.clone(), right.clone())),
        _ => None,
    }
}

fn chain_target(mut cur: Node, through_index: bool) -> Node {
    loop {
        let next = {
            let kk = cur.k();
            match &*kk {
                Kind::Paren { expr } => Some(expr.clone()),
                Kind::Index { obj, .. } if through_index => Some(obj.clone()),
                _ => None,
            }
        };
        match next {
            Some(n) => cur = n,
            None => return cur,
        }
    }
}

pub fn bind_text(inner: &str, params: &[String], vals: &[BVal], refs: &[usize]) -> Option<String> {
    let toks = tokenize_chars(inner)?;
    if toks.len() < 6
        || !tok_is_kw(&toks[0], "return")
        || !tok_is_kw(&toks[1], "function")
        || !tok_is_op(&toks[2], "(")
    {
        return None;
    }
    let mut k = 3usize;
    let mut names: Vec<String> = Vec::new();
    while k < toks.len() && toks[k].kind == Tk::Name {
        names.push(tok_name(&toks[k])?.to_string());
        k += 1;
        if k < toks.len() && tok_is_op(&toks[k], ",") {
            k += 1;
        }
    }
    if k < toks.len() && tok_is_op(&toks[k], "...") {
        k += 1;
    }
    if k >= toks.len() || !tok_is_op(&toks[k], ")") || names != params {
        return None;
    }
    let body_start = toks[k].pos + 1;
    let first = k + 1;
    if toks.len() < 2 {
        return None;
    }
    let mut last = toks.len() - 2;
    if tok_is_op(&toks[last], ";") {
        if last == 0 {
            return None;
        }
        last -= 1;
    }
    if !tok_is_kw(&toks[last], "end") {
        return None;
    }
    let body_end = toks[last].pos;
    let pidx: HashMap<&str, usize> = params
        .iter()
        .enumerate()
        .map(|(i, p)| (p.as_str(), i))
        .collect();
    let mut found = vec![0usize; params.len()];
    let mut subs: Vec<(usize, usize, String)> = Vec::new();
    let chars: Vec<char> = inner.chars().collect();
    for j in first..last {
        let t = &toks[j];
        let name = match tok_name(t) {
            Some(n) => n,
            None => continue,
        };
        let i = match pidx.get(name) {
            Some(i) => *i,
            None => continue,
        };
        if j > 0 && (tok_is_op(&toks[j - 1], ".") || tok_is_op(&toks[j - 1], ":")) {
            continue;
        }
        found[i] += 1;
        let v = &vals[i];
        let (lit, end, nxt_idx) = if let BVal::Table(tab) = v {
            if j + 4 >= toks.len() || !tok_is_op(&toks[j + 1], "[") {
                return None;
            }
            if !(toks[j + 2].kind == Tk::Str || toks[j + 2].kind == Tk::Number) {
                return None;
            }
            if !tok_is_op(&toks[j + 3], "]") {
                return None;
            }
            let key = match bval_key_from_tok(&toks[j + 2].tv) {
                Some(k) => k,
                None => return None,
            };
            let val = find_key(tab, &key).cloned().unwrap_or(BVal::Nil);
            let lit = lua_literal(&val);
            (lit, toks[j + 3].pos + 1, j + 4)
        } else {
            let lit = lua_literal(v);
            (lit, t.pos + name.chars().count(), j + 1)
        };
        let nxt = &toks[nxt_idx];
        let mut lit = lit;
        let expr_end = matches!(&nxt.tv, Tv::Op(op) if matches!(op.as_str(), "." | ":" | "[" | "(" | "{"))
            || nxt.kind == Tk::Str
            || nxt.kind == Tk::Interp;
        if expr_end {
            lit = format!("({})", lit);
            let p = &toks[j - 1];
            let stmt_start = matches!(p.kind, Tk::Name | Tk::Number | Tk::Str)
                || matches!(&p.tv, Tv::Op(op) if matches!(op.as_str(), ")" | "]" | "}" | "..."))
                || matches!(&p.tv, Tv::Kw(kw) if matches!(kw.as_str(), "end" | "nil" | "true" | "false"));
            if stmt_start {
                lit = format!(";{}", lit);
            }
        }
        subs.push((t.pos, end, lit));
    }
    if found != refs {
        return None;
    }
    let t0 = toks[0].pos;
    let prefix: String = chars[..t0.min(chars.len())].iter().collect();
    let between: String = chars[t0.min(chars.len())..body_start.min(chars.len())]
        .iter()
        .collect();
    let newlines = "\n".repeat(between.matches('\n').count());
    let mut out = String::new();
    out.push_str(&prefix);
    out.push_str(&newlines);
    let mut pos = body_start;
    for (s, e, lit) in subs {
        if s >= pos {
            out.extend(chars[pos.min(chars.len())..s.min(chars.len())].iter());
        }
        out.push_str(&lit);
        pos = e;
    }
    if pos < chars.len() {
        out.extend(chars[pos.min(chars.len())..body_end.min(chars.len())].iter());
    }
    Some(out)
}

// Made by LeakD

pub fn bind_inner(inner: &str, call_args: &[Node], vals: &[BVal]) -> Option<String> {
    let ast = parser::parse(inner).ok()?;
    if ast.len() != 1 {
        return None;
    }
    let exprs = match &*ast[0].k() {
        Kind::Return { exprs } if exprs.len() == 1 => exprs.clone(),
        _ => return None,
    };
    crate::syntax::scope::resolve(&ast);
    let fnnode = crate::loading::loader::unparen(&exprs[0]);
    let (params, is_vararg, fbody, pvars) = match &*fnnode.k() {
        Kind::Function(f) => (
            f.params.clone(),
            f.is_vararg,
            f.body.clone(),
            f.pvars.clone().unwrap_or_default(),
        ),
        _ => return None,
    };
    let mut nargs = call_args.len();
    if nargs > 0 && matches!(&*call_args[nargs - 1].k(), Kind::Vararg) {
        nargs -= 1;
        if !is_vararg {
            return None;
        }
    } else if is_vararg {
        for n in walk_block(&fbody) {
            if matches!(&*n.k(), Kind::Vararg) {
                return None;
            }
        }
    }
    if params.len() != nargs || vals.len() != nargs {
        return None;
    }
    let pv: HashMap<u64, usize> = pvars
        .iter()
        .enumerate()
        .map(|(i, v)| (crate::ir::var::var_id(v), i))
        .collect();
    for n in walk_block(&fbody) {
        match &*n.k() {
            Kind::Assign { targets, .. } => {
                for tg in targets.iter() {
                    let cur = chain_target(tg.clone(), true);
                    if let Some(v) = as_name_var(&cur) {
                        if pv.contains_key(&crate::ir::var::var_id(&v)) {
                            return None;
                        }
                    }
                }
            }
            Kind::CompoundAssign { target, .. } => {
                let cur = chain_target(target.clone(), true);
                if let Some(v) = as_name_var(&cur) {
                    if pv.contains_key(&crate::ir::var::var_id(&v)) {
                        return None;
                    }
                }
            }
            Kind::FunctionStat { target, .. } => {
                let cur = chain_target(target.clone(), true);
                if let Some(v) = as_name_var(&cur) {
                    if pv.contains_key(&crate::ir::var::var_id(&v)) {
                        return None;
                    }
                }
            }
            Kind::Method(d) => {
                let cur = chain_target(d.obj.clone(), false);
                if let Some(v) = as_name_var(&cur) {
                    if pv.contains_key(&crate::ir::var::var_id(&v)) {
                        return None;
                    }
                }
            }
            _ => {}
        }
    }
    let mut refs = vec![0usize; nargs];
    for n in walk_block(&fbody) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if let Some(i) = pv.get(&crate::ir::var::var_id(v)) {
                refs[*i] += 1;
            }
        }
    }
    if let Some(src) = bind_text(inner, &params, vals, &refs) {
        return Some(src);
    }
    let fn_ref = &fnnode;
    let mut sub = |n: &Node| -> Option<Node> {
        match &*n.k() {
            Kind::Index { obj, key } => {
                let cur = chain_target(obj.clone(), false);
                if let Some(v) = as_name_var(&cur) {
                    if let Some(i) = pv.get(&crate::ir::var::var_id(&v)) {
                        if let BVal::Table(tab) = &vals[*i] {
                            let kv = match &*key.k() {
                                Kind::Str(s) => Some(BVal::Str(s.to_string())),
                                Kind::Number(n) => Some(BVal::Num(n.to_num())),
                                _ => None,
                            };
                            if let Some(kv) = kv {
                                let val = find_key(tab, &kv).cloned().unwrap_or(BVal::Nil);
                                return Some(const_node_of(&val));
                            }
                        }
                    }
                }
                None
            }
            Kind::Name { var: Some(v), .. } => {
                if let Some(i) = pv.get(&crate::ir::var::var_id(v)) {
                    if !matches!(vals[*i], BVal::Table(_)) {
                        return Some(const_node_of(&vals[*i]));
                    }
                }
                None
            }
            _ => None,
        }
    };
    let body = match &*fn_ref.k() {
        Kind::Function(f) => f.body.clone(),
        _ => return None,
    };
    rewrite_block(&body, &mut sub);
    for n in walk_block(&body) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if pv.contains_key(&crate::ir::var::var_id(v)) {
                return None;
            }
        }
    }
    Some(to_source(&body, "\t", None))
}

pub fn blob_tail(body: &[Node]) -> Option<(Node, Option<Vec<Node>>)> {
    let last = body.last()?;
    let exprs = match &*last.k() {
        Kind::Return { exprs } if exprs.len() == 1 => exprs.clone(),
        _ => return None,
    };
    let uses = walk_block(body)
        .iter()
        .filter(|n| matches!(&*n.k(), Kind::Name { name, var: None } if &**name == "loadstring"))
        .count();
    if uses != 1 {
        return None;
    }
    let e = crate::loading::loader::unparen(&exprs[0]);
    let (ef, eargs) = as_call(&e)?;
    let inner = crate::loading::loader::unparen(&ef);
    if let Some((lf, la)) = as_call(&inner) {
        if matches!(&*lf.k(), Kind::Name { name, var: None } if &**name == "loadstring")
            && la.len() == 1
        {
            return Some((la[0].clone(), None));
        }
    }
    if let Some((func, args)) = as_call(&inner) {
        if args.is_empty() {
            let ls = crate::loading::loader::unparen(&func);
            if let Some((lf, la)) = as_call(&ls) {
                if matches!(&*lf.k(), Kind::Name { name, var: None } if &**name == "loadstring")
                    && la.len() == 1
                {
                    return Some((la[0].clone(), Some(eargs)));
                }
            }
        }
    }
    None
}

pub fn has_global_loadstring(body: &[Node]) -> bool {
    walk_block(body)
        .iter()
        .any(|n| matches!(&*n.k(), Kind::Name { name, var: None } if &**name == "loadstring"))
}

fn global_name(e: &Node) -> bool {
    matches!(&*e.k(), Kind::Name { name, var: None } if &**name == "loadstring" || &**name == "load")
}

fn loader_alias(body: &[Node]) -> Option<crate::ir::var::Var> {
    for st in body {
        let (v, e) = {
            let kk = st.k();
            match &*kk {
                Kind::Local(l)
                    if l.vars.as_ref().map(|x| x.len()) == Some(1) && l.exprs.len() == 1 =>
                {
                    (l.vars.clone().unwrap()[0].clone(), l.exprs[0].clone())
                }
                Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                    match as_name_var(&targets[0]) {
                        Some(v) => (v, exprs[0].clone()),
                        None => continue,
                    }
                }
                _ => continue,
            }
        };
        if let Some((op, left, right)) = as_binop(&e) {
            if op == "or" && global_name(&left) && global_name(&right) {
                let l = match &*left.k() {
                    Kind::Name { name, .. } => name.clone(),
                    _ => continue,
                };
                let r = match &*right.k() {
                    Kind::Name { name, .. } => name.clone(),
                    _ => continue,
                };
                if l != r {
                    return Some(v);
                }
            }
        }
    }
    None
}

fn literal_string(body: &[Node], e: &Node, seen: Option<&mut Vec<u64>>) -> Option<String> {
    let mut own: Vec<u64>;
    let seen: &mut Vec<u64> = match seen {
        Some(s) => s,
        None => {
            own = Vec::new();
            &mut own
        }
    };
    match &*e.k() {
        Kind::Str(s) => Some(s.to_string()),
        Kind::Paren { expr } => literal_string(body, expr, Some(seen)),
        Kind::BinOp { op, left, right } if *op == ".." => {
            let a = literal_string(body, left, Some(&mut seen.clone()))?;
            let b = literal_string(body, right, Some(seen))?;
            Some(a + &b)
        }
        Kind::Name { var: Some(v), .. } => {
            let id = crate::ir::var::var_id(v);
            if seen.contains(&id) {
                return None;
            }
            seen.push(id);
            for st in body {
                match &*st.k() {
                    Kind::Local(l) => {
                        let vars = l.vars.clone().unwrap_or_default();
                        if vars.iter().any(|x| crate::ir::var::var_id(x) == id)
                            && vars.len() == l.exprs.len()
                        {
                            let i = vars
                                .iter()
                                .position(|x| crate::ir::var::var_id(x) == id)
                                .unwrap();
                            return literal_string(body, &l.exprs[i], Some(seen));
                        }
                    }
                    Kind::Assign { targets, exprs } if targets.len() == exprs.len() => {
                        for (i, tg) in targets.iter().enumerate() {
                            if matches!(&*tg.k(), Kind::Name { var: Some(x), .. } if crate::ir::var::var_id(x) == id)
                            {
                                return literal_string(body, &exprs[i], Some(seen));
                            }
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        _ => None,
    }
}

fn loader_shell(body: &[Node]) -> Option<String> {
    let uses = walk_block(body)
        .iter()
        .filter(|n| matches!(&*n.k(), Kind::Name { var: None, name } if &**name == "loadstring" || &**name == "load"))
        .count();
    if uses != 2 {
        return None;
    }
    let alias = loader_alias(body)?;
    let mut src_expr: Option<Node> = None;
    for n in walk_block(body) {
        let (f, args) = match &*n.k() {
            Kind::Call { func, args } => (func.clone(), args.as_ref().clone()),
            _ => continue,
        };
        if let Kind::Name { name, var: None } = &*f.k() {
            if &**name == "pcall" && args.len() >= 2 {
                if let Kind::Name { var: Some(v), .. } = &*args[0].k() {
                    if crate::ir::var::var_id(v) == crate::ir::var::var_id(&alias) {
                        src_expr = Some(args[1].clone());
                        break;
                    }
                }
            }
        }
        let fvar = {
            let kk = f.k();
            match &*kk {
                Kind::Name { var: Some(v), .. } => Some(v.clone()),
                _ => None,
            }
        };
        if let Some(v) = fvar {
            if crate::ir::var::var_id(&v) == crate::ir::var::var_id(&alias) && !args.is_empty() {
                src_expr = Some(args[0].clone());
                break;
            }
        }
    }
    let src_expr = src_expr?;
    let src = literal_string(body, &src_expr, None)?;
    if src.chars().count() < 1000 {
        return None;
    }
    Some(src)
}

fn write_temp_latin1(src: &str) -> Option<String> {
    use std::io::Write;
    let mut dir = std::env::temp_dir();
    static N: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    dir.push(format!("mvblob_{}_{}.lua", std::process::id(), n));
    let bytes = crate::common::py::string_to_latin1(src)?;
    let mut f = std::fs::File::create(&dir).ok()?;
    f.write_all(&bytes).ok()?;
    Some(dir.to_string_lossy().to_string())
}

pub fn literal_blob(body: &[Node], log: &mut Log, depth: usize) -> Res<Option<String>> {
    let src = match loader_shell(body) {
        Some(s) => s,
        None => return Ok(None),
    };
    let inner_ast = match parser::parse(&src) {
        Ok(a) => a,
        Err(_) => return Ok(None),
    };
    let path = match write_temp_latin1(&src) {
        Some(p) => p,
        None => return Ok(None),
    };
    let result = (|| -> Res<Option<String>> {
        log.set("blob", (depth + 1).to_string());
        match deobfuscate_file(&path, log, depth + 1) {
            Ok(code) => Ok(Some(code)),
            Err(MvError::Rejected(_)) => {
                log.set("blob", "plain inner");
                if depth + 1 < MAX_BLOB_DEPTH && has_global_loadstring(&inner_ast) {
                    if let Some((_, args)) = blob_tail(&inner_ast) {
                        let nxt = extract_blob(&inner_ast, log, depth + 1, args.as_deref())?;
                        if let Some(n) = nxt {
                            return Ok(Some(n));
                        }
                    }
                }
                Ok(Some(src))
            }
            Err(e) => Err(e),
        }
    })();
    let _ = std::fs::remove_file(&path);
    result
}

pub fn extract_blob(
    body: &[Node],
    log: &mut Log,
    depth: usize,
    call_args: Option<&[Node]>,
) -> Res<Option<String>> {
    let shell_body = body.to_vec();
    let mut rw = |n: &Node| -> Option<Node> {
        if matches!(&*n.k(), Kind::Name { name, var: None } if &**name == "loadstring") {
            return Some(Name("__CAP", None));
        }
        None
    };
    rewrite_block(&shell_body, &mut rw);
    let shell = to_source(&shell_body, "\t", None);
    let (hook, tail) = match call_args {
        None => (
            format!("\treturn function() error(\"{}\") end\n", BLOB_STOP),
            "print(__ser(__out))\n".to_string(),
        ),
        Some(_) => (
            format!(
                "\treturn function() return function(...)\n\t\t__args = table.pack(...)\n\t\terror(\"{}\")\n\tend end\n",
                BLOB_STOP
            ),
            BLOB_ARGS_LUA.to_string(),
        ),
    };
    let driver = format!(
        "{}local __out, __args\nlocal function __CAP(s)\n\t__out = s\n{}end\nlocal __ok, __err = pcall(function(...)\n{}\nend)\n{}",
        SERIALIZE_LUA, hook, shell, tail
    );
    let out = match run_luau(&driver, 300) {
        Ok(o) => o,
        Err(e) => {
            let msg = format!("failed: {}", e);
            log.set("blob", msg.chars().take(120).collect::<String>());
            return Ok(None);
        }
    };
    let inner = match call_args {
        None => {
            let tok = out
                .trim_end()
                .rsplit('\n')
                .next()
                .unwrap_or("")
                .trim()
                .to_string();
            if !tok.starts_with('S') {
                log.set("blob", "capture failed");
                return Ok(None);
            }
            match deser(&tok) {
                SerVal::Str(s) => s,
                _ => {
                    log.set("blob", "capture failed");
                    return Ok(None);
                }
            }
        }
        Some(args) => {
            let (src, vals) = read_blob_args(&out);
            let (src, vals) = match (src, vals) {
                (Some(s), Some(v)) => (s, v),
                _ => {
                    log.set("blob", "capture failed");
                    return Ok(None);
                }
            };
            match bind_inner(&src, args, &vals) {
                Some(s) => s,
                None => {
                    log.set("blob", "factory form: arguments cannot be bound");
                    return Ok(None);
                }
            }
        }
    };
    let path = match write_temp_latin1(&inner) {
        Some(p) => p,
        None => return Ok(None),
    };
    let result = (|| -> Res<Option<String>> {
        log.set("blob", (depth + 1).to_string());
        match deobfuscate_file(&path, log, depth + 1) {
            Ok(code) => Ok(Some(code)),
            Err(MvError::Rejected(_)) => {
                log.set("blob", "plain inner");
                let ast = match parser::parse(&inner) {
                    Ok(a) => a,
                    Err(_) => return Ok(Some(inner.clone())),
                };
                if depth + 1 < MAX_BLOB_DEPTH && has_global_loadstring(&ast) {
                    if let Some((_, args)) = blob_tail(&ast) {
                        let nxt = extract_blob(&ast, log, depth + 1, args.as_deref())?;
                        if let Some(n) = nxt {
                            return Ok(Some(n));
                        }
                    }
                }
                Ok(Some(inner.clone()))
            }
            Err(e) => Err(e),
        }
    })();
    let _ = std::fs::remove_file(&path);
    result
}

// by prostone

const LOADER_HARNESS: &str = r##"
local __roblox_model = (function()
__MODEL__
return __roblox_model
end)()
local __M = __roblox_model(nil)
local __game = __M.new_object("DataModel")
local __services = {}
for _, n in ipairs({"Workspace", "ReplicatedStorage", "Players", "Lighting", "StarterGui", "CoreGui",
        "RunService", "UserInputService", "TweenService", "HttpService", "TeleportService", "VirtualUser"}) do
    local s = __M.new_object(n)
    s.Parent = __game
    __services[n] = s
end
local __http = function(self, url)
    print("__MV_HTTP\t" .. tostring(url))
    return ""
end
__game.HttpGet = __http
__game.HttpGetAsync = __http
__game.Request = __http
game = __game
workspace = __services.Workspace
debug = {traceback = __M.traceback, info = __M.info}
Enum = setmetatable({}, {
    __index = function(_, k)
        if type(k) == "string" and string.match(k, "^%u") then
            return setmetatable({}, {__call = function() error("attempt to call a EnumItem value", 2) end})
        end
        error(tostring(k) .. " is not a valid member of \"Enums\"", 2)
    end,
    __call = function() error("attempt to call a userdata value", 2) end,
})
local __load = function(s)
    print("__MV_LOAD\t" .. tostring(#tostring(s)))
    return function() end
end
loadstring = __load
load = __load
local __ok, __err = pcall(function(...)
__SRC__
end)
print("__MV_END\t" .. tostring(__ok) .. "\t" .. tostring(__err))
"##;

fn find_urls(src: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let b = src.as_bytes();
    let mut i = 0usize;
    while i < b.len() {
        let rest = &src[i..];
        let at = match rest.find("HttpGet") {
            Some(a) => i + a,
            None => break,
        };
        let mut j = at + "HttpGet".len();
        if src[j..].starts_with("Async") {
            j += "Async".len();
        }
        let mut k = j;
        while k < b.len() && (b[k] as char).is_whitespace() {
            k += 1;
        }
        if k < b.len() && b[k] == b'(' {
            k += 1;
            while k < b.len() && (b[k] as char).is_whitespace() {
                k += 1;
            }
            if k < b.len() && (b[k] == b'"' || b[k] == b'\'') {
                let q = b[k];
                k += 1;
                let start = k;
                while k < b.len() && b[k] != q {
                    k += 1;
                }
                if k < b.len() {
                    let url = &src[start..k];
                    if url.starts_with("http://") || url.starts_with("https://") {
                        if !out.iter().any(|u| u == url) {
                            out.push(url.to_string());
                        }
                    }
                }
            }
        }
        i = at + "HttpGet".len();
    }
    out
}

fn has_loader_dispatch(src: &str) -> bool {
    let b = src.as_bytes();
    let mut i = 0usize;
    while let Some(rel) = src[i..].find("while") {
        let at = i + rel;
        let mut k = at + 5;
        let boundary = at == 0 || !(b[at - 1] as char).is_alphanumeric();
        if !boundary {
            i = at + 5;
            continue;
        }
        while k < b.len() && (b[k] as char).is_whitespace() {
            k += 1;
        }
        let s1 = k;
        while k < b.len() && ((b[k] as char).is_ascii_alphanumeric() || b[k] == b'_') {
            k += 1;
        }
        if k == s1 {
            i = at + 5;
            continue;
        }
        while k < b.len() && (b[k] as char).is_whitespace() {
            k += 1;
        }
        if !src[k..].starts_with("do") {
            i = at + 5;
            continue;
        }
        k += 2;
        while k < b.len() && (b[k] as char).is_whitespace() {
            k += 1;
        }
        if !src[k..].starts_with("if") {
            i = at + 5;
            continue;
        }
        k += 2;
        while k < b.len() && (b[k] as char).is_whitespace() {
            k += 1;
        }
        let s2 = k;
        while k < b.len() && ((b[k] as char).is_ascii_alphanumeric() || b[k] == b'_') {
            k += 1;
        }
        if k == s2 {
            i = at + 5;
            continue;
        }
        while k < b.len() && (b[k] as char).is_whitespace() {
            k += 1;
        }
        if k < b.len() && (b[k] == b'<' || b[k] == b'>') {
            return true;
        }
        i = at + 5;
    }
    false
}

fn has_loader_marker(src: &str) -> bool {
    for name in ["getfenv", "newproxy"] {
        let b = src.as_bytes();
        let mut i = 0;
        while let Some(rel) = src[i..].find(name) {
            let at = i + rel;
            let before_ok =
                at == 0 || !((b[at - 1] as char).is_ascii_alphanumeric() || b[at - 1] == b'_');
            let after = at + name.len();
            let after_ok = after >= b.len()
                || !((b[after] as char).is_ascii_alphanumeric() || b[after] == b'_');
            if before_ok && after_ok {
                return true;
            }
            i = after;
        }
    }
    false
}

fn has_literal_loader(src: &str) -> bool {
    let string_marker = src.contains("\"loadstring\"") || src.contains("'loadstring'");
    let fetch_marker = src.contains("\"HttpGet\"")
        || src.contains("'HttpGet'")
        || src.contains("\"HttpGetAsync\"")
        || src.contains("'HttpGetAsync'")
        || src.contains("\"request\"")
        || src.contains("'request'");
    string_marker && fetch_marker
}

pub fn loader_target(src: &str, log: &mut Log, timeout: u64) -> Vec<String> {
    let urls = find_urls(src);
    if !urls.is_empty() {
        log.loader = urls.clone();
        return urls;
    }
    let literal = has_literal_loader(src);
    let vm_shell = has_loader_dispatch(src) && has_loader_marker(src);
    if !(literal || vm_shell) {
        return Vec::new();
    }
    let code = LOADER_HARNESS
        .replace("__MODEL__", crate::vm::fox::roblox_model_source())
        .replace("__SRC__", &crate::vm::fox::one_line(src));
    let out = match run_luau(&code, timeout) {
        Ok(o) => o,
        Err(e) => {
            let msg = format!("probe failed: {}", e);
            log.set("loader", msg.chars().take(120).collect::<String>());
            return Vec::new();
        }
    };
    let mut urls: Vec<String> = Vec::new();
    for line in out.split('\n') {
        if let Some(rest) = line.strip_prefix("__MV_HTTP\t") {
            let url = rest.trim();
            if !url.is_empty() && !urls.iter().any(|u| u == url) {
                urls.push(url.to_string());
            }
        }
    }
    if !urls.is_empty() {
        log.loader = urls.clone();
    }
    urls
}

// Powered by LeakD
