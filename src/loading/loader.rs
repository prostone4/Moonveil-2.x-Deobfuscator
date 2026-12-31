// Powered by LeakD

use std::collections::HashMap;
use std::fs;
use std::path::Path;

use crate::common::error::{MvError, Res};
use crate::syntax::ast::*;
use crate::vm::runtime::{run_luau, SERIALIZE_LUA};

pub const NL: &str = "\n";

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

pub fn unparen_conditions(stats: &[Node]) {
    for n in walk_block(stats) {
        let mut k = n.km();
        match &mut *k {
            Kind::If(s) => {
                s.tests = s.tests.iter().map(unparen).collect();
            }
            Kind::While { cond, .. } => {
                *cond = unparen(cond);
            }
            Kind::Repeat { cond, .. } => {
                *cond = unparen(cond);
            }
            _ => {}
        }
    }
}

pub struct Sample {
    pub path: String,
    pub name: String,
    pub src: String,
    pub ast: Vec<Node>,
    pub pre: Vec<Node>,
    pub call: Node,
    pub table: Node,
    pub perm_method: String,
    pub direct: bool,
    pub names: Vec<String>,
    pub entry: String,
    pub elements: Vec<Node>,
    pub named: HashMap<String, Node>,
    pub fields: HashMap<String, Node>,
    pub field_index: HashMap<String, i64>,
    pub main_name: String,
    pub entry_init: Vec<Node>,
    pub entry_param: String,
}

impl Sample {
    pub fn new(path: &str, raw: Option<Vec<u8>>, ast: Option<Vec<Node>>) -> Res<Sample> {
        let name = Path::new(path)
            .file_name()
            .map(|s| s.to_string_lossy().to_string())
            .unwrap_or_default();
        let raw = match raw {
            Some(r) => r,
            None => fs::read(path).map_err(|e| MvError::Loader(format!("{}: {}", path, e)))?,
        };
        let src = crate::common::py::latin1_to_string(&raw);
        let ast = match ast {
            Some(a) => a,
            None => crate::syntax::parser::parse(&src)
                .map_err(|e| MvError::Loader(format!("parse: {}", e)))?,
        };
        unparen_conditions(&ast);
        let mut s = Sample {
            path: path.to_string(),
            name,
            src,
            ast: ast.clone(),
            pre: Vec::new(),
            call: Nil(),
            table: Nil(),
            perm_method: String::new(),
            direct: false,
            names: Vec::new(),
            entry: String::new(),
            elements: Vec::new(),
            named: HashMap::new(),
            fields: HashMap::new(),
            field_index: HashMap::new(),
            main_name: String::new(),
            entry_init: Vec::new(),
            entry_param: String::new(),
        };
        s.layout()?;
        Ok(s)
    }

    fn layout(&mut self) -> Res<()> {
        let last = match self.ast.last() {
            Some(l) => l.clone(),
            None => return Err(MvError::Loader("unexpected top-level layout".into())),
        };
        let ret_expr = {
            let k = last.k();
            match &*k {
                Kind::Return { exprs } if exprs.len() == 1 => Some(exprs[0].clone()),
                _ => None,
            }
        };
        let ret_expr = match ret_expr {
            Some(e) => e,
            None => return Err(MvError::Loader("unexpected top-level layout".into())),
        };
        self.pre = self.ast[..self.ast.len() - 1].to_vec();
        let mut call = ret_expr;
        let wrapped = {
            let k = call.k();
            match &*k {
                Kind::Function(f)
                    if f.body.len() == 1
                        && matches!(&*f.body[0].k(), Kind::Return { exprs } if exprs.len() == 1) =>
                {
                    match &*f.body[0].k() {
                        Kind::Return { exprs } => Some(unparen(&exprs[0])),
                        _ => None,
                    }
                }
                _ => None,
            }
        };
        if let Some(w) = wrapped {
            call = w;
        }
        if let Kind::Call { func, .. } = &*call.k() {
            if let Kind::Method(d) = &*func.k() {
                return Err(MvError::Loader(format!("unsupported variant: {}", d.name)));
            }
        }
        let m = {
            let k = call.k();
            match &*k {
                Kind::Method(d) => Some((d.obj.clone(), d.name.clone(), d.args.clone())),
                _ => None,
            }
        };
        let (tbl_node, method_name, args) = match m {
            Some(x) => x,
            None => return Err(MvError::Loader("expected wrapper method call".into())),
        };
        let tbl = unparen(&tbl_node);
        if !matches!(&*tbl.k(), Kind::Table(_)) {
            return Err(MvError::Loader("expected helper table".into()));
        }
        self.call = call.clone();
        self.table = tbl.clone();
        self.perm_method = method_name.clone();
        self.direct = args.is_empty() || (args.len() == 1 && matches!(&*args[0].k(), Kind::Vararg));
        if self.direct {
            let fields = {
                let tk = tbl.k();
                match &*tk {
                    Kind::Table(f) => f.to_vec(),
                    _ => unreachable!(),
                }
            };
            if fields
                .iter()
                .any(|Field(kind, _, _)| *kind != FieldKind::Named)
            {
                return Err(MvError::Loader("unexpected helper table layout".into()));
            }
            let mut names = Vec::new();
            let mut elements = Vec::new();
            for Field(_, k, v) in &fields {
                let name = match k.as_ref().and_then(node_str) {
                    Some(s) => s.to_string(),
                    None => return Err(MvError::Loader("unexpected helper table layout".into())),
                };
                names.push(name);
                elements.push(v.clone());
            }
            self.names = names;
            self.elements = elements.clone();
            self.table = Table(
                elements
                    .iter()
                    .map(|v| Field(FieldKind::Pos, None, v.clone()))
                    .collect(),
            );
            self.named = HashMap::new();
            self.entry = method_name.clone();
            return Ok(());
        }
        if args.len() < 2 || !matches!(&*args[0].k(), Kind::Table(_)) {
            return Err(MvError::Loader("unexpected wrapper call".into()));
        }
        let arg0_fields = {
            let ak = args[0].k();
            match &*ak {
                Kind::Table(f) => f.to_vec(),
                _ => unreachable!(),
            }
        };
        let mut names = Vec::new();
        for Field(_, _, v) in &arg0_fields {
            match &*v.k() {
                Kind::Str(s) => names.push(s.to_string()),
                _ => return Err(MvError::Loader("unexpected wrapper call".into())),
            }
        }
        self.names = names;
        self.entry = match &*args[1].k() {
            Kind::Str(s) => s.to_string(),
            _ => return Err(MvError::Loader("unexpected wrapper call".into())),
        };
        let tbl_fields = {
            let tk = tbl.k();
            match &*tk {
                Kind::Table(f) => f.to_vec(),
                _ => unreachable!(),
            }
        };
        self.elements = tbl_fields
            .iter()
            .filter(|Field(kind, _, _)| *kind == FieldKind::Pos)
            .map(|Field(_, _, v)| v.clone())
            .collect();
        self.named = HashMap::new();
        for Field(kind, k, v) in &tbl_fields {
            if *kind != FieldKind::Pos {
                if let Some(s) = k.as_ref().and_then(node_str) {
                    self.named.insert(s.to_string(), v.clone());
                }
            }
        }
        Ok(())
    }

    pub fn table_source(&self) -> String {
        expr_to_source(&self.table)
    }

    fn call_args0(&self) -> Node {
        match &*self.call.k() {
            Kind::Method(d) => d.args.first().cloned().unwrap_or_else(Nil),
            _ => Nil(),
        }
    }

    pub fn object_code(&self) -> String {
        if self.direct {
            let names = format!(
                "{{{}}}",
                self.names
                    .iter()
                    .map(|n| quote_string(n))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            let mut s = String::new();
            s.push_str("local __O = {}");
            s.push_str(NL);
            s.push_str(&format!(
                "for __i, __n in ipairs({}) do __O[__n] = __T[__i] __O[__i] = __T[__i] end",
                names
            ));
            s.push_str(NL);
            return s;
        }
        let mut s = String::new();
        s.push_str("__T.__mv_id = function(self) return self end");
        s.push_str(NL);
        s.push_str(&format!(
            "local __O = __T:{}({}, \"__mv_id\")",
            self.perm_method,
            expr_to_source(&self.call_args0())
        ));
        s.push_str(NL);
        s
    }

    pub fn resolve_permutation(&mut self) -> Res<()> {
        if self.direct {
            self.fields = self
                .names
                .iter()
                .cloned()
                .zip(self.elements.iter().cloned())
                .collect();
            self.field_index = self
                .names
                .iter()
                .enumerate()
                .map(|(i, n)| (n.clone(), (i + 1) as i64))
                .collect();
            self.entry_lookup()?;
            return Ok(());
        }
        let names_src = expr_to_source(&self.call_args0());
        let mut code = String::new();
        code.push_str(SERIALIZE_LUA);
        code.push_str("local __T = ");
        code.push_str(&self.table_source());
        code.push('\n');
        code.push_str("__T.__mv_id = function(self) return self end\n");
        code.push_str(&format!(
            "local __O = __T:{}({}, \"__mv_id\")\n",
            self.perm_method, names_src
        ));
        code.push_str(&format!("local __n = {}\n", self.elements.len()));
        code.push_str(&format!(
            "\nfor _, name in ipairs({}) do\n  local v = rawget(__O, name)\n  local found = -1\n  for i = 1, __n do if rawequal(__T[i], v) then found = i break end end\n  print(name, found)\nend\n",
            names_src
        ));
        let out = match run_luau(&code, 600) {
            Ok(o) => o,
            Err(e) => return Err(MvError::Loader(e.to_string())),
        };
        self.fields = self.named.clone();
        self.field_index.clear();
        for line in out.split('\n') {
            if line.is_empty() {
                continue;
            }
            let mut parts = line.split('\t');
            let n = match parts.next() {
                Some(n) => n.to_string(),
                None => continue,
            };
            let i = match parts.next().and_then(|x| x.trim().parse::<i64>().ok()) {
                Some(i) => i,
                None => continue,
            };
            if i < 1 {
                return Err(MvError::Loader(format!("could not resolve helper {}", n)));
            }
            if let Some(el) = self.elements.get((i - 1) as usize) {
                self.fields.insert(n.clone(), el.clone());
            }
            self.field_index.insert(n, i);
        }
        self.entry_lookup()?;
        Ok(())
    }

    fn entry_lookup(&mut self) -> Res<()> {
        let ent = match self.fields.get(&self.entry) {
            Some(e) => e.clone(),
            None => return Err(MvError::Loader(format!("missing helper {}", self.entry))),
        };
        let (body, params) = {
            let k = ent.k();
            match &*k {
                Kind::Function(f) => (f.body.clone(), f.params.clone()),
                _ => return Err(MvError::Loader("unexpected entry function".into())),
            }
        };
        let last = match body.last() {
            Some(l) if matches!(&*l.k(), Kind::Return { .. }) => l.clone(),
            _ => return Err(MvError::Loader("unexpected entry function".into())),
        };
        let exprs = match &*last.k() {
            Kind::Return { exprs } => exprs.clone(),
            _ => unreachable!(),
        };
        let ret = match exprs.first() {
            Some(e) => e.clone(),
            None => return Err(MvError::Loader("unexpected entry function".into())),
        };
        let name = {
            let k = ret.k();
            match &*k {
                Kind::Call { func, .. } => match &*func.k() {
                    Kind::Method(d) if matches!(&*d.obj.k(), Kind::Name { .. }) => {
                        Some(d.name.clone())
                    }
                    _ => None,
                },
                _ => None,
            }
        };
        let name = match name {
            Some(n) => n,
            None => return Err(MvError::Loader("unexpected entry return".into())),
        };
        self.main_name = name;
        self.entry_init = body[..body.len() - 1].to_vec();
        self.entry_param = params.first().cloned().unwrap_or_default();
        Ok(())
    }

    pub fn harness_prefix(&self) -> String {
        let mut code = String::new();
        code.push_str(SERIALIZE_LUA);
        code.push_str("local __T = ");
        code.push_str(&self.table_source());
        code.push('\n');
        code.push_str(&self.object_code());
        let mut init_body = self.entry_init.clone();
        init_body.push(Return(vec![]));
        let init = Function(vec![self.entry_param.clone()], false, init_body, None);
        code.push_str("local __init = ");
        code.push_str(&expr_to_source(&init));
        code.push('\n');
        code.push_str("__init(__O)\n");
        code
    }
}

// LeakD deobfuscator - leakd.fr
