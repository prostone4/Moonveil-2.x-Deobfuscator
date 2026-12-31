// Made by LeakD

use std::collections::HashSet;
use std::fmt;
use std::path::Path;

use crate::common::py::latin1_to_string;
use crate::syntax::ast::{expr_to_source, walk_block, FieldKind, Kind, Node};

#[derive(Clone, PartialEq, Eq)]
pub struct Rejected {
    pub message: String,
}

impl Rejected {
    pub fn new(message: impl Into<String>) -> Rejected {
        Rejected {
            message: message.into(),
        }
    }
}

impl fmt::Display for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

impl fmt::Debug for Rejected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl std::error::Error for Rejected {}

impl From<Rejected> for crate::common::error::MvError {
    fn from(e: Rejected) -> crate::common::error::MvError {
        crate::common::error::MvError::Rejected(e.message)
    }
}

#[derive(Debug)]
pub enum LoadError {
    Io(std::io::Error),
    Rejected(Rejected),
}

impl fmt::Display for LoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LoadError::Io(e) => fmt::Display::fmt(e, f),
            LoadError::Rejected(e) => fmt::Display::fmt(e, f),
        }
    }
}

impl std::error::Error for LoadError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            LoadError::Io(e) => Some(e),
            LoadError::Rejected(e) => Some(e),
        }
    }
}

impl From<std::io::Error> for LoadError {
    fn from(e: std::io::Error) -> LoadError {
        LoadError::Io(e)
    }
}

impl From<Rejected> for LoadError {
    fn from(e: Rejected) -> LoadError {
        LoadError::Rejected(e)
    }
}

pub struct Loaded {
    pub raw: Vec<u8>,
    pub ast: Vec<Node>,
}

const BITOPS: &[&str] = &[
    "bxor", "bor", "band", "bnot", "lshift", "rshift", "btest", "extract", "replace",
];

fn is_helper_value(n: &Node) -> bool {
    matches!(
        &*n.k(),
        Kind::Function(_) | Kind::Table(_) | Kind::Index { .. } | Kind::Call { .. }
    )
}

fn bytes_contain(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

pub fn unparen(e: &Node) -> Node {
    let mut cur = e.clone();
    loop {
        let next = {
            let k = cur.k();
            match &*k {
                Kind::Paren { expr } => Some(expr.clone()),
                _ => None,
            }
        };
        match next {
            Some(n) => cur = n,
            None => return cur,
        }
    }
}

fn trunc20(n: &Node) -> String {
    expr_to_source(n).chars().take(20).collect()
}

pub fn helper_fingerprint(tbl: &Node) -> bool {
    let k = tbl.k();
    let fields = match &*k {
        Kind::Table(fields) => fields,
        _ => return false,
    };
    for crate::syntax::ast::Field(_, _, val) in fields {
        match &*val.k() {
            Kind::Index { obj, key } => {
                if let Kind::Name { name, var } = &*obj.k() {
                    if var.is_none() && &**name == "bit32" {
                        if let Kind::Str(s) = &*key.k() {
                            if BITOPS.contains(&s.as_ref()) {
                                return true;
                            }
                        }
                    }
                }
            }
            Kind::Call { func, args } => {
                let f = unparen(func);
                let fk = f.k();
                match &*fk {
                    Kind::Name { name, var }
                        if var.is_none() && &**name == "getfenv" && args.is_empty() =>
                    {
                        return true;
                    }
                    Kind::Function(fd) => {
                        if let Some(st) = fd.body.first() {
                            if let Kind::Local(l) = &*st.k() {
                                if l.exprs.len() == 3
                                    && l.exprs.iter().all(|e| {
                                        matches!(
                                            &*e.k(),
                                            Kind::Name { name, var }
                                                if var.is_none()
                                                    && (&**name == "type"
                                                        || &**name == "getmetatable"
                                                        || &**name == "pairs")
                                        )
                                    })
                                {
                                    return true;
                                }
                            }
                            if let Kind::LocalFunction(s) = &*st.k() {
                                if let Kind::Function(fd2) = &*s.func.k() {
                                    if fd2.name.as_deref() == Some("m") && fd2.params.len() == 3 {
                                        for n in walk_block(&fd2.body) {
                                            if let Kind::Call { func, args } = &*n.k() {
                                                if let Kind::Name { name, var } = &*func.k() {
                                                    if var.is_none()
                                                        && &**name == "m"
                                                        && args.len() == 3
                                                    {
                                                        return true;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    false
}

fn uv_block(
    stmts: &[Node],
    scope: &HashSet<String>,
    targets: &HashSet<String>,
    reads: &mut HashSet<String>,
) -> HashSet<String> {
    let mut scope = scope.clone();
    for st in stmts {
        uv_node(st, &scope, targets, reads);
        match &*st.k() {
            Kind::Local(l) => {
                for n in &l.names {
                    scope.insert(n.clone());
                }
            }
            Kind::LocalFunction(s) => {
                scope.insert(s.name.clone());
            }
            _ => {}
        }
    }
    scope
}

fn uv_node(
    n: &Node,
    scope: &HashSet<String>,
    targets: &HashSet<String>,
    reads: &mut HashSet<String>,
) {
    let k = n.k();
    match &*k {
        Kind::Name { name, .. } => {
            if targets.contains(&**name) && !scope.contains(&**name) {
                reads.insert(name.to_string());
            }
        }
        Kind::Function(f) => {
            let mut inner = scope.clone();
            for p in &f.params {
                if p != "..." {
                    inner.insert(p.clone());
                }
            }
            uv_block(&f.body, &inner, targets, reads);
        }
        Kind::Do { body } => {
            uv_block(body, scope, targets, reads);
        }
        Kind::While { cond, body } => {
            uv_node(cond, scope, targets, reads);
            uv_block(body, scope, targets, reads);
        }
        Kind::Repeat { body, cond } => {
            let inner = uv_block(body, scope, targets, reads);
            uv_node(cond, &inner, targets, reads);
        }
        Kind::If(st) => {
            for (c, b) in st.tests.iter().zip(st.blocks.iter()) {
                uv_node(c, scope, targets, reads);
                uv_block(b, scope, targets, reads);
            }
            if let Some(o) = &st.orelse {
                if !o.is_empty() {
                    uv_block(o, scope, targets, reads);
                }
            }
        }
        Kind::NumFor(st) => {
            uv_node(&st.start, scope, targets, reads);
            uv_node(&st.stop, scope, targets, reads);
            if let Some(step) = &st.step {
                uv_node(step, scope, targets, reads);
            }
            let mut inner = scope.clone();
            inner.insert(st.var.clone());
            uv_block(&st.body, &inner, targets, reads);
        }
        Kind::GenFor(st) => {
            for e in &st.exprs {
                uv_node(e, scope, targets, reads);
            }
            let mut inner = scope.clone();
            for name in &st.names {
                inner.insert(name.clone());
            }
            uv_block(&st.body, &inner, targets, reads);
        }
        Kind::Table(fields) => {
            for crate::syntax::ast::Field(_, key, val) in fields {
                if let Some(key) = key {
                    uv_node(key, scope, targets, reads);
                }
                uv_node(val, scope, targets, reads);
            }
        }
        _ => {
            for c in k.children() {
                uv_node(&c, scope, targets, reads);
            }
        }
    }
}

pub fn upvalue_reads(body: &[Node], targets: &HashSet<String>) -> HashSet<String> {
    let mut reads = HashSet::new();
    uv_block(body, &HashSet::new(), targets, &mut reads);
    reads
}

fn find_truncated(raw: &[u8]) -> Option<(String, String, usize)> {
    const LIT: &[u8] = b"... (";
    let mut i = 0;
    while i + LIT.len() <= raw.len() {
        if &raw[i..i + LIT.len()] == LIT {
            if let Some((g1, g2)) = truncated_groups(&raw[i + LIT.len()..]) {
                return Some((g1, g2, i));
            }
        }
        i += 1;
    }
    None
}

fn truncated_groups(s: &[u8]) -> Option<(String, String)> {
    let mut j = 0;
    while j < s.len() && s[j].is_ascii_digit() {
        j += 1;
    }
    if j == 0 {
        return None;
    }
    let mut k = j;
    if k < s.len() && (s[k] == b'.' || s[k] == b',') {
        let mut d = k + 1;
        while d < s.len() && s[d].is_ascii_digit() {
            d += 1;
        }
        if d > k + 1 {
            k = d;
        }
    }
    if k >= s.len() || s[k] != b' ' {
        return None;
    }
    let unit_start = k + 1;
    for unit in [&b"KB"[..], &b"MB"[..], &b"B"[..]] {
        let end = unit_start + unit.len();
        if end <= s.len() && &s[unit_start..end] == unit {
            if s[end..].starts_with(b" left)") {
                let g1: String = s[..k].iter().map(|&b| b as char).collect();
                let g2: String = unit.iter().map(|&b| b as char).collect();
                return Some((g1, g2));
            }
        }
    }
    None
}

pub fn validate(ast: &[Node], raw: &[u8]) -> Result<(), Rejected> {
    let last = match ast.last() {
        Some(n) => n,
        None => return Err(Rejected::new("not MoonVeil")),
    };
    let first = match &*last.k() {
        Kind::Return { exprs } if exprs.len() == 1 => exprs[0].clone(),
        _ => return Err(Rejected::new("not MoonVeil")),
    };

    let mut call = unparen(&first);
    let mut wrapper_params: Vec<String> = Vec::new();
    let mut wrapper_body: Option<Vec<Node>> = None;

    let wrapper = {
        let k = call.k();
        match &*k {
            Kind::Function(f)
                if f.body.len() == 1
                    && matches!(&*f.body[0].k(), Kind::Return { exprs } if exprs.len() == 1) =>
            {
                let params: Vec<String> = f
                    .params
                    .iter()
                    .filter(|p| p.as_str() != "...")
                    .cloned()
                    .collect();
                let body = f.body.clone();
                let inner = match &*f.body[0].k() {
                    Kind::Return { exprs } => exprs[0].clone(),
                    _ => unreachable!(),
                };
                Some((params, body, inner))
            }
            _ => None,
        }
    };
    if let Some((params, body, inner)) = wrapper {
        wrapper_params = params;
        wrapper_body = Some(body);
        call = unparen(&inner);
    }

    let bytecode_name = {
        let k = call.k();
        match &*k {
            Kind::Call { func, .. } => match &*func.k() {
                Kind::Method(d) => Some(d.name.clone()),
                _ => None,
            },
            _ => None,
        }
    };
    if let Some(name) = bytecode_name {
        let other = if bytes_contain(raw, b"__luaq_vm_") {
            " (LuaQ VM, not MoonVeil)"
        } else {
            ""
        };
        return Err(Rejected::new(format!(
            "unsupported variant: {}{}",
            name, other
        )));
    }

    let (mobj, margs) = {
        let k = call.k();
        match &*k {
            Kind::Method(d) => (d.obj.clone(), d.args.clone()),
            _ => return Err(Rejected::new("not MoonVeil: bad wrapper")),
        }
    };
    let tbl = unparen(&mobj);
    if !matches!(&*tbl.k(), Kind::Table(_)) {
        return Err(Rejected::new("not MoonVeil: no helper table"));
    }

    if !wrapper_params.is_empty() {
        let targets: HashSet<String> = wrapper_params.iter().cloned().collect();
        let body = wrapper_body.expect("wrapper body");
        let reads = upvalue_reads(&body, &targets);
        if !reads.is_empty() {
            let mut sorted: Vec<&str> = reads.iter().map(|s| s.as_str()).collect();
            sorted.sort();
            return Err(Rejected::new(format!(
                "missing VM payload: {}",
                sorted.join(", ")
            )));
        }
    }

    let direct = margs.is_empty() || (margs.len() == 1 && matches!(&*margs[0].k(), Kind::Vararg));
    if direct {
        let field_count = match &*tbl.k() {
            Kind::Table(fields) => fields.len(),
            _ => 0,
        };
        if field_count < 8 {
            return Err(Rejected::new(format!(
                "not MoonVeil: helper table too small ({})",
                field_count
            )));
        }
        let k = tbl.k();
        if let Kind::Table(fields) = &*k {
            for crate::syntax::ast::Field(kind, key, val) in fields {
                let key_is_string = key
                    .as_ref()
                    .map_or(false, |n| matches!(&*n.k(), Kind::Str(_)));
                if *kind != FieldKind::Named || !key_is_string || !is_helper_value(val) {
                    let ks = match key {
                        Some(n) => trunc20(n),
                        None => "?".to_string(),
                    };
                    let vs = trunc20(val);
                    return Err(Rejected::new(format!(
                        "not MoonVeil: bad helper field {}={}",
                        ks, vs
                    )));
                }
            }
        }
    } else {
        if margs.len() < 2
            || !matches!(&*margs[0].k(), Kind::Table(_))
            || !matches!(&*margs[1].k(), Kind::Str(_))
        {
            return Err(Rejected::new("not MoonVeil: bad wrapper call"));
        }
        let k = margs[0].k();
        if let Kind::Table(fields) = &*k {
            for crate::syntax::ast::Field(_, _, val) in fields {
                if !matches!(&*val.k(), Kind::Str(_)) {
                    return Err(Rejected::new(format!(
                        "not MoonVeil: bad helper name {}",
                        trunc20(val)
                    )));
                }
            }
        }
    }

    if !helper_fingerprint(&tbl) {
        return Err(Rejected::new("not MoonVeil: unknown obfuscator"));
    }
    Ok(())
}

pub fn parse_checked(raw: &[u8]) -> Result<Vec<Node>, Rejected> {
    let src = latin1_to_string(raw);
    let ast = match crate::syntax::parser::parse(&src) {
        Ok(ast) => ast,
        Err(e) => {
            if let Some((g1, g2, off)) = find_truncated(raw) {
                return Err(Rejected::new(format!(
                    "file too large / truncated ({} {} left, byte {})",
                    g1, g2, off
                )));
            }
            return Err(Rejected::new(format!("invalid Lua: {}", e)));
        }
    };

    validate(&ast, raw)?;
    Ok(ast)
}

pub fn load_checked(path: impl AsRef<Path>) -> Result<Loaded, LoadError> {
    let raw = std::fs::read(path.as_ref())?;
    let ast = parse_checked(&raw)?;
    Ok(Loaded { raw, ast })
}

// by prostone
