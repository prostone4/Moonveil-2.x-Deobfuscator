// Coded by prostone

use std::collections::HashMap;
use std::rc::Rc;

use crate::common::py::{char_len, decode_utf8, format_number, Num};
use crate::output::sourceguard::{same_line_for, SameLineRanges};
use crate::syntax::ast::{
    bin_pri, is_ident, quote_string, source_string_literal, Field, FieldKind, FuncExpr, IfExprData,
    Kind, MethodData, Node, Printer, UNARY_PRI,
};

struct DocData {
    kind: DocKind,
    width: f64,
}

#[derive(Clone)]
struct Doc(Rc<DocData>);

enum DocKind {
    Text(String),
    Cat(Vec<Doc>),
    Nest(Doc),
    Group(Doc),
    Line(Option<&'static str>),
    FillLine(usize),
}

impl Doc {
    fn width(&self) -> f64 {
        self.0.width
    }
}

impl From<&str> for Doc {
    fn from(value: &str) -> Doc {
        text(value)
    }
}

impl From<String> for Doc {
    fn from(value: String) -> Doc {
        text(&value)
    }
}

fn text(value: &str) -> Doc {
    let width = if value.contains('\n') {
        f64::INFINITY
    } else {
        char_len(value) as f64
    };
    Doc(Rc::new(DocData {
        kind: DocKind::Text(value.to_string()),
        width,
    }))
}

fn cat(parts: Vec<Doc>) -> Doc {
    let width = parts.iter().map(|p| p.0.width).sum();
    Doc(Rc::new(DocData {
        kind: DocKind::Cat(parts),
        width,
    }))
}

macro_rules! cat {
    ($($part:expr),* $(,)?) => {
        cat(vec![$(Doc::from($part)),*])
    };
}

fn join(sep: Doc, parts: Vec<Doc>) -> Doc {
    let mut result = Vec::new();
    for part in parts {
        if !result.is_empty() {
            result.push(sep.clone());
        }
        result.push(part);
    }
    cat(result)
}

fn nest(doc: Doc) -> Doc {
    Doc(Rc::new(DocData {
        kind: DocKind::Nest(doc.clone()),
        width: doc.0.width,
    }))
}

fn group(doc: Doc) -> Doc {
    Doc(Rc::new(DocData {
        kind: DocKind::Group(doc.clone()),
        width: doc.0.width,
    }))
}

fn line(value: Option<&'static str>, width: f64) -> Doc {
    Doc(Rc::new(DocData {
        kind: DocKind::Line(value),
        width,
    }))
}

fn soft() -> Doc {
    line(Some(" "), 1.0)
}

fn zero() -> Doc {
    line(Some(""), 0.0)
}

fn hard() -> Doc {
    line(None, f64::INFINITY)
}

fn fill_line(value: usize) -> Doc {
    Doc(Rc::new(DocData {
        kind: DocKind::FillLine(value),
        width: 1.0,
    }))
}

fn one_line(doc: &Doc) -> Doc {
    match &doc.0.kind {
        DocKind::Line(value) => text(value.unwrap_or(" ")),
        DocKind::FillLine(_) => text(" "),
        DocKind::Cat(parts) => cat(parts.iter().map(one_line).collect()),
        DocKind::Nest(inner) | DocKind::Group(inner) => one_line(inner),
        DocKind::Text(_) => doc.clone(),
    }
}

fn expandtabs_len(s: &str, tabsize: usize) -> usize {
    let mut column = 0usize;
    let mut chars = s.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '\t' => column += tabsize - column % tabsize,
            '\n' => column = 0,
            '\r' => {
                column = 0;
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
            }
            _ => column += 1,
        }
    }
    column
}

type StackItem = (usize, bool, Doc);

fn fits(remaining: i64, stack: &mut Vec<StackItem>) -> bool {
    let mut remaining = remaining;
    while remaining >= 0 && !stack.is_empty() {
        let (depth, flat, doc) = stack.pop().unwrap();
        match &doc.0.kind {
            DocKind::Text(value) => {
                if value.contains('\n') {
                    let first = value.split('\n').next().unwrap_or("");
                    return remaining >= char_len(first) as i64;
                }
                remaining -= char_len(value) as i64;
            }
            DocKind::Line(value) => {
                if value.is_none() || !flat {
                    return true;
                }
                remaining -= char_len(value.unwrap()) as i64;
            }
            DocKind::FillLine(_) => {
                if !flat {
                    return true;
                }
                remaining -= 1;
            }
            DocKind::Cat(parts) => {
                for item in parts.iter().rev() {
                    stack.push((depth, flat, item.clone()));
                }
            }
            DocKind::Nest(inner) => stack.push((depth + 1, flat, inner.clone())),
            DocKind::Group(inner) => stack.push((depth, true, inner.clone())),
        }
    }
    remaining >= 0
}

fn fill_limit(width: usize, depth: usize, indent_width: i64) -> i64 {
    let base = depth as i64 * indent_width;
    let soft_limit = std::cmp::min(60, (width * 3 / 5) as i64);
    std::cmp::max(width as i64, base + soft_limit)
}

fn render(doc: &Doc, width: usize, indent: &str) -> String {
    let mut stack: Vec<StackItem> = vec![(0, false, doc.clone())];
    let mut out = String::new();
    let mut column: i64 = 0;
    let mut pending_indent: usize = 0;
    let mut fresh = true;
    let indent_width = expandtabs_len(indent, 4) as i64;

    while let Some((depth, flat, doc)) = stack.pop() {
        match &doc.0.kind {
            DocKind::Text(value) => {
                if value.is_empty() {
                    continue;
                }
                if fresh {
                    out.push_str(&indent.repeat(pending_indent));
                    column = indent_width * pending_indent as i64;
                    fresh = false;
                }
                out.push_str(value);
                if value.contains('\n') {
                    let last = value.rsplit('\n').next().unwrap_or("");
                    column = expandtabs_len(last, 4) as i64;
                } else {
                    column += char_len(value) as i64;
                }
            }
            DocKind::Line(value) => {
                if flat && value.is_some() {
                    let value = value.unwrap();
                    out.push_str(value);
                    column += char_len(value) as i64;
                } else {
                    out.push('\n');
                    fresh = true;
                    pending_indent = depth;
                    column = depth as i64 * indent_width;
                }
            }
            DocKind::FillLine(value) => {
                let limit = fill_limit(width, depth, indent_width);
                if flat || column + 1 + *value as i64 <= limit {
                    out.push(' ');
                    column += 1;
                } else {
                    out.push('\n');
                    fresh = true;
                    pending_indent = depth;
                    column = depth as i64 * indent_width;
                }
            }
            DocKind::Cat(parts) => {
                for item in parts.iter().rev() {
                    stack.push((depth, flat, item.clone()));
                }
            }
            DocKind::Nest(inner) => stack.push((depth + 1, flat, inner.clone())),
            DocKind::Group(inner) => {
                let limit = fill_limit(width, depth, indent_width);
                let available = limit - column;
                let mut probe = stack.clone();
                probe.push((depth, true, inner.clone()));
                let candidate = inner.0.width <= available as f64 && fits(available, &mut probe);
                stack.push((depth, candidate, inner.clone()));
            }
        }
    }
    out
}

struct PrettyPrinter<'a> {
    width: usize,
    indent: String,
    legacy: Printer,
    strings: HashMap<(String, bool), Doc>,
    compact: bool,
    same_line: &'a SameLineRanges,
}

impl<'a> PrettyPrinter<'a> {
    fn new(width: usize, indent: &str, same_line: &'a SameLineRanges) -> PrettyPrinter<'a> {
        assert!(width >= 20, "line width must be at least 20");
        assert!(
            !indent.is_empty() && indent.chars().all(|c| c.is_whitespace()),
            "indent must contain whitespace only"
        );
        PrettyPrinter {
            width,
            indent: indent.to_string(),
            legacy: Printer::new(indent),
            strings: HashMap::new(),
            compact: false,
            same_line,
        }
    }

    fn separated(&self, items: Vec<Doc>) -> Doc {
        join(cat![",", soft()], items)
    }

    fn enclosed(&self, opening: &str, items: Vec<Doc>, closing: &str, trailing: bool) -> Doc {
        if items.is_empty() {
            return text(&format!("{}{}", opening, closing));
        }
        let mut body = self.separated(items);
        if trailing {
            body = cat![body, ","];
        }
        group(cat![opening, nest(cat![zero(), body]), zero(), closing])
    }

    fn arguments(&mut self, args: &[Node]) -> Doc {
        if args.len() == 1 && matches!(&*args[0].k(), Kind::Function(_)) {
            return cat![text("("), self.expr(&args[0]), text(")")];
        }
        let items = self.expr_list(args);
        self.enclosed("(", items, ")", false)
    }

    fn string(&mut self, value: &str) -> Doc {
        let key = (value.to_string(), self.compact);
        if let Some(cached) = self.strings.get(&key) {
            return cached.clone();
        }
        let literal = if !value.contains('\r') && !self.compact {
            source_string_literal(value)
        } else {
            None
        };
        let literal = match literal {
            Some(literal) => {
                let literal = fix_long_bracket(&literal, value);
                let bytes: Vec<u8> = literal.chars().map(|c| c as u32 as u8).collect();
                match decode_utf8(&bytes) {
                    Some(chars) => chars.into_iter().collect(),
                    None => literal,
                }
            }
            None => quote_string(value),
        };
        let result = text(&literal);
        self.strings.insert(key, result.clone());
        result
    }

    fn prefix(&mut self, expr: &Node) -> Doc {
        let result = self.expr(expr);
        if !matches!(
            &*expr.k(),
            Kind::Name { .. }
                | Kind::Index { .. }
                | Kind::Call { .. }
                | Kind::Method { .. }
                | Kind::Paren { .. }
        ) {
            cat![text("("), result, text(")")]
        } else {
            result
        }
    }

    fn operand(&mut self, expr: &Node, priority: i32, right: bool) -> Doc {
        let result = self.expr(expr);
        if needs_paren(expr, priority, right) {
            cat![text("("), result, text(")")]
        } else {
            result
        }
    }

    fn expr_list(&mut self, exprs: &[Node]) -> Vec<Doc> {
        exprs.iter().map(|e| self.expr(e)).collect()
    }

    fn expr(&mut self, expr: &Node) -> Doc {
        let k = expr.k();
        match &*k {
            Kind::Name { name, .. } => text(name),
            Kind::Number(v) => text(&format_number(&v.to_num())),
            Kind::Str(s) => self.string(s),
            Kind::Nil => text("nil"),
            Kind::TrueE => text("true"),
            Kind::FalseE => text("false"),
            Kind::Vararg => text("..."),
            Kind::Paren { expr } => cat![text("("), self.expr(expr), text(")")],
            Kind::Index { obj, key } => {
                let ident = match &*key.k() {
                    Kind::Str(s) if is_ident(s) => Some(s.to_string()),
                    _ => None,
                };
                match ident {
                    Some(name) => cat![self.prefix(obj), ".", name],
                    None => cat![self.prefix(obj), "[", self.expr(key), "]"],
                }
            }
            Kind::Call { func, args } => cat![self.prefix(func), self.arguments(args)],
            Kind::Method(d) => {
                let MethodData { obj, name, args } = &**d;
                let mut chain: Vec<(String, Vec<Node>)> = vec![(name.clone(), args.clone())];
                let mut root = obj.clone();
                loop {
                    let next = match &*root.k() {
                        Kind::Method(d) => Some((d.obj.clone(), d.name.clone(), d.args.clone())),
                        _ => None,
                    };
                    match next {
                        Some((inner, name, args)) => {
                            chain.push((name, args));
                            root = inner;
                        }
                        None => break,
                    }
                }
                chain.reverse();
                let first = &chain[0];
                let base = cat![
                    self.prefix(&root),
                    ":",
                    first.0.as_str(),
                    self.arguments(&first.1)
                ];
                if chain.len() == 1 {
                    return base;
                }
                let mut rest: Vec<Doc> = Vec::new();
                for (name, args) in &chain[1..] {
                    rest.push(zero());
                    rest.push(text(":"));
                    rest.push(text(name));
                    rest.push(self.arguments(args));
                }
                group(cat![base, nest(cat(rest))])
            }
            Kind::BinOp { op, left, right } => {
                let (lp, rp) = bin_pri(op.as_str());
                let mut operands = vec![right.clone()];
                let mut left = left.clone();
                if lp == rp {
                    loop {
                        let next = match &*left.k() {
                            Kind::BinOp {
                                op: lop,
                                left: inner,
                                right,
                            } if lop == op => Some((inner.clone(), right.clone())),
                            _ => None,
                        };
                        match next {
                            Some((inner, right)) => {
                                operands.push(right);
                                left = inner;
                            }
                            None => break,
                        }
                    }
                }
                let first = self.operand(&left, lp, false);
                let mut rest: Vec<Doc> = Vec::new();
                for operand in operands.iter().rev() {
                    rest.push(soft());
                    rest.push(text(op.as_str()));
                    rest.push(text(" "));
                    rest.push(self.operand(operand, rp, true));
                }
                group(cat![first, nest(cat(rest))])
            }
            Kind::UnOp { op, operand } => {
                let mut value = self.expr(operand);
                let (is_binop, is_ifexpr, binop, unop_minus, number_minus) = match &*operand.k() {
                    Kind::BinOp { op: o, .. } => (true, false, Some(o.as_str()), false, false),
                    Kind::IfExpr { .. } => (false, true, None, false, false),
                    Kind::UnOp { op: o, .. } => (false, false, None, *o == "-", false),
                    Kind::Number(v) => (
                        false,
                        false,
                        None,
                        false,
                        format_number(&v.to_num()).starts_with('-'),
                    ),
                    _ => (false, false, None, false, false),
                };
                if is_ifexpr
                    || (is_binop && {
                        let o = binop.as_deref().unwrap_or("");
                        bin_pri(o).0 < UNARY_PRI + 2 || o != "^"
                    })
                {
                    value = cat![text("("), value, text(")")];
                }
                let sep = if *op == "not" || (*op == "-" && (unop_minus || number_minus)) {
                    " "
                } else {
                    ""
                };
                cat![op.as_str(), sep, value]
            }
            Kind::Table(fields) => {
                let mut items = Vec::new();
                let mut multiline_field = false;
                for Field(kind, key, value) in fields {
                    if matches!(&*value.k(), Kind::Function(_) | Kind::ClosureExpr(_)) {
                        multiline_field = true;
                    }
                    if *kind == FieldKind::Pos {
                        items.push(self.expr(value));
                    } else {
                        let named = match key {
                            Some(key) => match &*key.k() {
                                Kind::Str(s) if *kind == FieldKind::Named || is_ident(&**s) => {
                                    Some(s.to_string())
                                }
                                _ => None,
                            },
                            None => None,
                        };
                        let kdoc = match named {
                            Some(name) => text(&name),
                            None => {
                                let kd = key
                                    .as_ref()
                                    .map(|key| self.expr(key))
                                    .unwrap_or_else(|| text(""));
                                cat![text("["), kd, text("]")]
                            }
                        };
                        items.push(group(cat![kdoc, text(" = "), self.expr(value)]));
                    }
                }
                self.enclosed("{", items, "}", multiline_field)
            }
            Kind::Function(func) => self.function(func, "function", false),
            Kind::ClosureExpr(closure) => {
                if let Some(func) = &closure.func {
                    if let Kind::Function(f) = &*func.k() {
                        return self.function(f, "function", false);
                    }
                }
                text(&self.legacy.expr(expr, 0))
            }
            Kind::IfExpr(d) => {
                let IfExprData {
                    conds,
                    values,
                    orelse,
                } = &**d;
                let mut pieces: Vec<Doc> = Vec::new();
                for (i, (cond, value)) in conds.iter().zip(values.iter()).enumerate() {
                    if i > 0 {
                        pieces.push(soft());
                    }
                    pieces.push(text(if i == 0 { "if " } else { "elseif " }));
                    pieces.push(self.expr(cond));
                    pieces.push(text(" then "));
                    pieces.push(self.expr(value));
                }
                pieces.push(soft());
                pieces.push(text("else "));
                pieces.push(self.expr(orelse));
                group(cat(pieces))
            }
            _ => text(&self.legacy.expr(expr, 0)),
        }
    }

    fn function(&mut self, func: &FuncExpr, head: &str, method: bool) -> Doc {
        let mut params: Vec<&str> = func.params.iter().map(|p| p.as_str()).collect();
        if method && !params.is_empty() {
            params.remove(0);
        }
        if func.is_vararg {
            params.push("...");
        }
        let items: Vec<Doc> = params.iter().map(|p| text(p)).collect();
        let signature = cat![head, self.enclosed("(", items, ")", false)];
        if func.body.is_empty() {
            return cat![signature, " end"];
        }
        let body = self.block(&func.body);
        cat![signature, nest(cat![hard(), body]), hard(), text("end")]
    }

    fn names(&self, names: &[String]) -> Doc {
        if names.is_empty() {
            return text("");
        }
        let mut parts = vec![text(&names[0])];
        for name in &names[1..] {
            parts.push(cat![text(","), fill_line(char_len(name) + 1), text(name)]);
        }
        cat(parts)
    }

    fn assignment(&mut self, lhs: Doc, exprs: &[Node], operator: &str) -> Doc {
        if exprs.is_empty() {
            return lhs;
        }
        if exprs.len() == 1
            && matches!(
                &*exprs[0].k(),
                Kind::Table(_)
                    | Kind::Function(_)
                    | Kind::ClosureExpr(_)
                    | Kind::Call { .. }
                    | Kind::Method { .. }
            )
        {
            return cat![lhs, operator, " ", self.expr(&exprs[0])];
        }
        let items = self.expr_list(exprs);
        let rhs = self.separated(items);
        group(cat![lhs, operator, nest(cat![soft(), rhs])])
    }

    fn header(&mut self, keyword: &str, condition: &Node, ending: &str) -> Doc {
        group(cat![
            keyword,
            nest(cat![soft(), self.expr(condition)]),
            soft(),
            ending
        ])
    }

    fn stat(&mut self, stat: &Node) -> Doc {
        let k = stat.k();
        match &*k {
            Kind::Local(local) => {
                let mut names = local.names.clone();
                if let Some(attribs) = &local.attribs {
                    if !attribs.is_empty() {
                        names = names
                            .iter()
                            .zip(attribs.iter())
                            .map(|(n, a)| match a {
                                Some(a) if !a.is_empty() => format!("{} <{}>", n, a),
                                _ => n.clone(),
                            })
                            .collect();
                    }
                }
                let lhs = cat![text("local "), nest(self.names(&names))];
                self.assignment(lhs, &local.exprs, " =")
            }
            Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                if let Kind::Function(f) = &*exprs[0].k() {
                    if let Some(name) = self.func_name(&targets[0]) {
                        let method = !f.params.is_empty()
                            && f.params[0] == "self"
                            && matches!(&*targets[0].k(), Kind::Index { .. });
                        let head = if method {
                            match name.rfind('.') {
                                Some(dot) => {
                                    format!("function {}:{}", &name[..dot], &name[dot + 1..])
                                }
                                None => format!("function {}", name),
                            }
                        } else {
                            format!("function {}", name)
                        };
                        return self.function(f, &head, method);
                    }
                }
                let items = self.expr_list(targets);
                let lhs = group(self.separated(items));
                self.assignment(lhs, exprs, " =")
            }
            Kind::Assign { targets, exprs } => {
                let items = self.expr_list(targets);
                let lhs = group(self.separated(items));
                self.assignment(lhs, exprs, " =")
            }
            Kind::CompoundAssign { op, target, expr } => {
                let lhs = self.expr(target);
                let operator = format!(" {}=", op);
                self.assignment(lhs, std::slice::from_ref(expr), &operator)
            }
            Kind::CallStat { call } => self.expr(call),
            Kind::Return { exprs } => {
                if exprs.is_empty() {
                    return text("return");
                }
                let items = self.expr_list(exprs);
                let rhs = self.separated(items);
                group(cat![text("return"), nest(cat![soft(), rhs])])
            }
            Kind::If(ifstat) => {
                let mut parts: Vec<Doc> = Vec::new();
                for (i, (cond, body)) in ifstat.tests.iter().zip(ifstat.blocks.iter()).enumerate() {
                    if i > 0 {
                        parts.push(hard());
                    }
                    parts.push(self.header(if i == 0 { "if" } else { "elseif" }, cond, "then"));
                    parts.push(nest(cat![hard(), self.block(body)]));
                }
                if let Some(orelse) = &ifstat.orelse {
                    if !orelse.is_empty() {
                        parts.push(hard());
                        parts.push(text("else"));
                        parts.push(nest(cat![hard(), self.block(orelse)]));
                    }
                }
                parts.push(hard());
                parts.push(text("end"));
                cat(parts)
            }
            Kind::Do { body } => cat![
                text("do"),
                nest(cat![hard(), self.block(body)]),
                hard(),
                text("end")
            ],
            Kind::While { cond, body } => cat![
                self.header("while", cond, "do"),
                nest(cat![hard(), self.block(body)]),
                hard(),
                text("end")
            ],
            Kind::Repeat { body, cond } => cat![
                text("repeat"),
                nest(cat![hard(), self.block(body)]),
                hard(),
                group(cat![text("until"), nest(cat![soft(), self.expr(cond)])])
            ],
            Kind::NumFor(numfor) => {
                let mut values = vec![self.expr(&numfor.start), self.expr(&numfor.stop)];
                if let Some(step) = &numfor.step {
                    values.push(self.expr(step));
                }
                let head = group(cat![
                    text(&format!("for {} =", numfor.var)),
                    nest(cat![soft(), self.separated(values)]),
                    soft(),
                    text("do")
                ]);
                cat![
                    head,
                    nest(cat![hard(), self.block(&numfor.body)]),
                    hard(),
                    text("end")
                ]
            }
            Kind::GenFor(genfor) => {
                let values = self.expr_list(&genfor.exprs);
                let head = group(cat![
                    text("for "),
                    nest(self.names(&genfor.names)),
                    text(" in"),
                    nest(cat![soft(), self.separated(values)]),
                    soft(),
                    text("do")
                ]);
                cat![
                    head,
                    nest(cat![hard(), self.block(&genfor.body)]),
                    hard(),
                    text("end")
                ]
            }
            Kind::LocalFunction(localfn) => {
                let head = format!("local function {}", localfn.name);
                let func = localfn.func.k();
                if let Kind::Function(f) = &*func {
                    self.function(f, &head, false)
                } else {
                    drop(func);
                    self.legacy_stat(stat)
                }
            }
            Kind::FunctionStat {
                target,
                func,
                is_method,
            } => {
                let method_head = if *is_method {
                    match &*target.k() {
                        Kind::Index { obj, key } => match &*key.k() {
                            Kind::Str(s) => {
                                Some((format!("function {}:{}", self.legacy.expr(obj, 0), s), true))
                            }
                            _ => None,
                        },
                        _ => None,
                    }
                } else {
                    None
                };
                let (head, method) = match method_head {
                    Some((head, method)) => (head, method),
                    None => match self.func_name(target) {
                        Some(name) => (format!("function {}", name), false),
                        None => {
                            let lhs = self.expr(target);
                            return self.assignment(lhs, std::slice::from_ref(func), " =");
                        }
                    },
                };
                let func = func.k();
                if let Kind::Function(f) = &*func {
                    self.function(f, &head, method)
                } else {
                    drop(func);
                    self.legacy_stat(stat)
                }
            }
            Kind::Break => text("break"),
            Kind::Continue => text("continue"),
            Kind::Comment { text: comment } => {
                if self.compact {
                    let mut level = String::new();
                    let flat = comment.replace('\r', " ").replace('\n', " ");
                    while flat.contains(&format!("]{}]", level)) {
                        level.push('=');
                    }
                    let mut out = String::from("--[");
                    out.push_str(&level);
                    out.push('[');
                    out.push_str(&flat);
                    out.push(']');
                    out.push_str(&level);
                    out.push(']');
                    return text(&out);
                }
                let lines = comment
                    .split('\n')
                    .map(|line| text(&format!("-- {}", line)))
                    .collect();
                join(hard(), lines)
            }
            Kind::Close { var } => {
                if self.compact {
                    return cat![text("--[[close "), self.expr(var), text("]]")];
                }
                cat![text("-- close "), self.expr(var)]
            }
            _ => self.legacy_stat(stat),
        }
    }

    fn starts_parenthesis(&self, stat: &Node) -> bool {
        let expr: Option<Node> = match &*stat.k() {
            Kind::CallStat { call } => Some(call.clone()),
            Kind::Assign { targets, .. } if !targets.is_empty() => Some(targets[0].clone()),
            Kind::CompoundAssign { target, .. } => Some(target.clone()),
            _ => None,
        };
        let mut expr = match expr {
            Some(expr) => expr,
            None => return false,
        };
        loop {
            let next = match &*expr.k() {
                Kind::Index { obj, .. } => Some(obj.clone()),
                Kind::Method(d) => Some(d.obj.clone()),
                Kind::Call { func, .. } => Some(func.clone()),
                _ => None,
            };
            match next {
                Some(node) => expr = node,
                None => break,
            }
        }
        let starts_with_name = matches!(&*expr.k(), Kind::Name { .. });
        !starts_with_name
    }

    fn stream_block(&mut self, stats: &[Node]) -> String {
        let comment = |n: &Node| matches!(&*n.k(), Kind::Comment { .. } | Kind::Close { .. });
        let real_count = stats.iter().filter(|n| !comment(n)).count();
        let table: &'a SameLineRanges = self.same_line;
        let ranges: &[(usize, usize)] = if self.compact {
            &[]
        } else {
            same_line_for(table, stats)
        };
        let mut index = 0usize;
        let mut out = String::new();
        let mut emitted_any = false;
        let mut prior_block = false;
        let mut pending: Option<Doc> = None;
        let mut comments: Vec<Doc> = Vec::new();
        while index < stats.len() {
            let stat = stats[index].clone();
            let end = range_end(ranges, index);
            let doc = match end {
                Some(end) => {
                    let prior = self.compact;
                    self.compact = true;
                    let stop = end.min(stats.len());
                    let doc = one_line(&self.block(&stats[index..stop]));
                    self.compact = prior;
                    index = end;
                    doc
                }
                None => {
                    let doc = self.stat(&stat);
                    index += 1;
                    doc
                }
            };
            if comment(&stat) {
                comments.push(doc);
                continue;
            }
            if self.starts_parenthesis(&stat) && pending.is_some() {
                let prev = pending.take().unwrap();
                pending = Some(cat![prev, ";"]);
            }
            let mut is_block = is_separated(&stat)
                || stat
                    .k()
                    .children()
                    .iter()
                    .any(|node| matches!(&*node.k(), Kind::Function(_)));
            if matches!(&*stat.k(), Kind::Local(_) | Kind::Assign { .. })
                && doc.width() > self.width as f64
            {
                let has_table = match &*stat.k() {
                    Kind::Local(local) => local
                        .exprs
                        .iter()
                        .any(|e| matches!(&*e.k(), Kind::Table(_))),
                    Kind::Assign { exprs, .. } => {
                        exprs.iter().any(|e| matches!(&*e.k(), Kind::Table(_)))
                    }
                    _ => false,
                };
                is_block = is_block || has_table;
            }
            if let Some(prev) = pending.take() {
                out.push_str(&render(&prev, self.width, &self.indent));
                emitted_any = true;
                out.push('\n');
                if real_count >= 3 && (is_block || prior_block) {
                    out.push('\n');
                }
            }
            for c in comments.drain(..) {
                out.push_str(&render(&c, self.width, &self.indent));
                out.push('\n');
            }
            prior_block = is_block;
            pending = Some(doc);
        }
        if let Some(prev) = pending.take() {
            out.push_str(&render(&prev, self.width, &self.indent));
            emitted_any = true;
        }
        for c in comments.drain(..) {
            if emitted_any || !out.is_empty() {
                out.push('\n');
            }
            out.push_str(&render(&c, self.width, &self.indent));
        }
        out
    }

    fn block(&mut self, stats: &[Node]) -> Doc {
        let mut entries: Vec<(Node, Doc)> = Vec::new();
        let mut previous_real: Option<usize> = None;
        let table: &'a SameLineRanges = self.same_line;
        let ranges: &[(usize, usize)] = if self.compact {
            &[]
        } else {
            same_line_for(table, stats)
        };
        let mut index = 0usize;
        while index < stats.len() {
            let stat = stats[index].clone();
            let end = range_end(ranges, index);
            let doc = match end {
                Some(end) => {
                    let prior = self.compact;
                    self.compact = true;
                    let stop = end.min(stats.len());
                    let doc = one_line(&self.block(&stats[index..stop]));
                    self.compact = prior;
                    index = end;
                    doc
                }
                None => {
                    let doc = self.stat(&stat);
                    index += 1;
                    doc
                }
            };
            let comment = matches!(&*stat.k(), Kind::Comment { .. } | Kind::Close { .. });
            if !comment && self.starts_parenthesis(&stat) && previous_real.is_some() {
                let previous = previous_real.unwrap();
                let previous_doc = entries[previous].1.clone();
                entries[previous].1 = cat![previous_doc, ";"];
            }
            entries.push((stat, doc));
            if !comment {
                previous_real = Some(entries.len() - 1);
            }
        }
        let real_count = entries
            .iter()
            .filter(|(stat, _)| !matches!(&*stat.k(), Kind::Comment { .. } | Kind::Close { .. }))
            .count();
        let mut result: Vec<Doc> = Vec::new();
        let mut prior_block = false;
        let mut comments: Vec<Doc> = Vec::new();
        for (stat, doc) in &entries {
            if matches!(&*stat.k(), Kind::Comment { .. } | Kind::Close { .. }) {
                comments.push(doc.clone());
                continue;
            }
            let mut is_block = is_separated(stat)
                || stat
                    .k()
                    .children()
                    .iter()
                    .any(|node| matches!(&*node.k(), Kind::Function(_)));
            if matches!(&*stat.k(), Kind::Local(_) | Kind::Assign { .. })
                && doc.width() > self.width as f64
            {
                let has_table = match &*stat.k() {
                    Kind::Local(local) => local
                        .exprs
                        .iter()
                        .any(|e| matches!(&*e.k(), Kind::Table(_))),
                    Kind::Assign { exprs, .. } => {
                        exprs.iter().any(|e| matches!(&*e.k(), Kind::Table(_)))
                    }
                    _ => false,
                };
                is_block = is_block || has_table;
            }
            if !result.is_empty() {
                result.push(hard());
                if real_count >= 3 && (is_block || prior_block) {
                    result.push(hard());
                }
            }
            for comment in comments.drain(..) {
                result.push(comment);
                result.push(hard());
            }
            result.push(doc.clone());
            prior_block = is_block;
        }
        for comment in comments.drain(..) {
            if !result.is_empty() {
                result.push(hard());
            }
            result.push(comment);
        }
        cat(result)
    }

    fn func_name(&self, tg: &Node) -> Option<String> {
        let mut parts = Vec::new();
        let mut cur = tg.clone();
        loop {
            let next = match &*cur.k() {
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

    fn legacy_stat(&self, stat: &Node) -> Doc {
        let mut printer = Printer::new(&self.indent);
        printer.stat(stat, 0, None);
        text(&printer.lines.join("\n"))
    }
}

fn is_separated(stat: &Node) -> bool {
    matches!(
        &*stat.k(),
        Kind::If(_)
            | Kind::While { .. }
            | Kind::Repeat { .. }
            | Kind::Do { .. }
            | Kind::NumFor(_)
            | Kind::GenFor(_)
            | Kind::LocalFunction(_)
            | Kind::FunctionStat { .. }
    )
}

fn range_end(ranges: &[(usize, usize)], index: usize) -> Option<usize> {
    let mut end = None;
    for (start, stop) in ranges {
        if *start == index {
            end = Some(*stop);
        }
    }
    end
}

fn fix_long_bracket(literal: &str, value: &str) -> String {
    let chars: Vec<char> = literal.chars().collect();
    let mut level = 0usize;
    let mut index = 1usize;
    while chars.get(index) == Some(&'=') {
        level += 1;
        index += 1;
    }
    if chars.get(index) != Some(&'[') || chars.get(index + 1) != Some(&'\n') {
        return literal.to_string();
    }
    let prefix_len = index + 2;
    let correct_len = prefix_len + char_len(value) + level + 2;
    if chars.len() != correct_len + 1 {
        return literal.to_string();
    }
    let mut chars = chars;
    let extra = prefix_len + char_len(value);
    if chars.get(extra) == Some(&']') {
        chars.remove(extra);
    }
    chars.into_iter().collect()
}

fn needs_paren(sub: &Node, pri: i32, is_right: bool) -> bool {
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

pub fn to_source(stats: &[Node], indent: &str, width: usize) -> String {
    let empty: SameLineRanges = Vec::new();
    to_source_same_line(stats, indent, width, &empty)
}

pub fn to_source_same_line(
    stats: &[Node],
    indent: &str,
    width: usize,
    same_line: &SameLineRanges,
) -> String {
    let mut printer = PrettyPrinter::new(width, indent, same_line);
    let mut out = if same_line.is_empty() {
        printer.stream_block(stats)
    } else {
        render(&printer.block(stats), width, indent)
    };
    out.push('\n');
    out
}

// Made by LeakD
