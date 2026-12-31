// prostone @ leakd.fr

use crate::common::py::{parse_number, Num};
use crate::syntax::ast::*;

#[derive(Debug)]
pub struct LuaSyntaxError(pub String);

impl std::fmt::Display for LuaSyntaxError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

pub type PResult<T> = Result<T, LuaSyntaxError>;

fn err<T>(msg: &str) -> PResult<T> {
    Err(LuaSyntaxError(msg.to_string()))
}

#[derive(Clone, Debug)]
pub enum Tv {
    Name(String),
    Kw(String),
    Num(Num),
    Str(String),
    Parts(Vec<InterpPart>),
    Op(String),
    None,
}

#[derive(Clone, Debug)]
pub enum InterpPart {
    Text(String),
    Expr(String),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tk {
    Name,
    Kw,
    Number,
    Str,
    Interp,
    Op,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Tok {
    pub kind: Tk,
    pub val: Tv,
    pub pos: usize,
}

const ESCAPES: &[(char, char)] = &[
    ('n', '\n'),
    ('t', '\t'),
    ('r', '\r'),
    ('a', '\u{7}'),
    ('b', '\u{8}'),
    ('f', '\u{c}'),
    ('v', '\u{b}'),
    ('\\', '\\'),
    ('"', '"'),
    ('\'', '\''),
    ('\n', '\n'),
];

fn escape_of(c: char) -> Option<char> {
    ESCAPES.iter().find(|(k, _)| *k == c).map(|(_, v)| *v)
}

struct Chars<'a> {
    s: &'a str,
    b: &'a [u8],
}

impl<'a> Chars<'a> {
    fn ch(&self, i: usize) -> Option<char> {
        if i >= self.b.len() {
            return None;
        }
        let b = self.b[i];
        if b < 0x80 {
            return Some(b as char);
        }
        self.s[i..].chars().next()
    }
    fn len(&self) -> usize {
        self.b.len()
    }
    fn advance(&self, i: usize) -> usize {
        let b = self.b[i];
        if b < 0x80 {
            i + 1
        } else {
            i + self.s[i..]
                .chars()
                .next()
                .map(|c| c.len_utf8())
                .unwrap_or(1)
        }
    }
}

fn read_short_string(src: &str, pos: usize, q: char) -> PResult<(String, usize)> {
    let cs = Chars {
        s: src,
        b: src.as_bytes(),
    };
    let n = cs.len();
    let mut out = String::new();
    let mut i = pos;
    loop {
        if i >= n {
            return err("unfinished string");
        }
        let c = cs.ch(i).unwrap();
        if c == q {
            return Ok((out, i + 1));
        }
        if c == '\n' {
            return err("unfinished string");
        }
        if c == '\\' {
            i += 1;
            if i >= n {
                return err("unfinished string");
            }
            let c = cs.ch(i).unwrap();
            if let Some(e) = escape_of(c) {
                out.push(e);
                i += 1;
            } else if c == '\r' {
                out.push('\n');
                i += 1;
                if i < n && cs.ch(i) == Some('\n') {
                    i += 1;
                }
            } else if c == 'x' {
                let h1 = cs.ch(i + 1).and_then(|c| c.to_digit(16));
                let h2 = cs.ch(i + 2).and_then(|c| c.to_digit(16));
                match (h1, h2) {
                    (Some(a), Some(b)) => {
                        out.push(char::from_u32(a * 16 + b).unwrap_or('\0'));
                        i += 3;
                    }
                    _ => return err("invalid escape \\x"),
                }
            } else if c == 'z' {
                i += 1;
                while i < n {
                    match cs.ch(i).unwrap() {
                        ' ' | '\t' | '\r' | '\n' | '\u{c}' | '\u{b}' => i = cs.advance(i),
                        _ => break,
                    }
                }
            } else if c == 'u' {
                let mut j = i;
                while j < n && cs.ch(j) != Some('}') {
                    j += 1;
                }
                if j >= n {
                    return err("invalid escape \\u");
                }
                let hex: String = src[i + 2..j].to_string();
                let cp = u32::from_str_radix(&hex, 16)
                    .map_err(|_| LuaSyntaxError("invalid escape \\u".into()))?;
                let ch = char::from_u32(cp).unwrap_or('\u{fffd}');
                let mut buf = [0u8; 4];
                let enc = ch.encode_utf8(&mut buf);
                for b in enc.as_bytes() {
                    out.push(*b as char);
                }
                i = j + 1;
            } else if c.is_ascii_digit() {
                let mut j = i;
                while j < n && j < i + 3 && cs.ch(j).map(|c| c.is_ascii_digit()).unwrap_or(false) {
                    j += 1;
                }
                let v: u32 = src[i..j].parse().unwrap_or(0);
                out.push(char::from_u32(v & 0xFF).unwrap_or('\0'));
                i = j;
            } else {
                return Err(LuaSyntaxError(format!("invalid escape \\{}", c)));
            }
        } else {
            let mut j = i;
            while j < n {
                let cj = cs.ch(j).unwrap();
                if cj == q || cj == '\\' || cj == '\n' {
                    break;
                }
                j = cs.advance(j);
            }
            out.push_str(&src[i..j]);
            i = j;
        }
    }
}

fn read_interp_string(src: &str, pos: usize) -> PResult<(Vec<InterpPart>, usize)> {
    let cs = Chars {
        s: src,
        b: src.as_bytes(),
    };
    let n = cs.len();
    let mut parts = Vec::new();
    let mut i = pos + 1;
    let mut seg = String::new();
    loop {
        if i >= n {
            return err("unfinished interpolated string");
        }
        let c = cs.ch(i).unwrap();
        if c == '`' || c == '{' {
            if !seg.is_empty() {
                let mut fake = seg.clone();
                fake.push('\0');
                let (v, _) = read_short_string(&fake, 0, '\0')?;
                parts.push(InterpPart::Text(v));
            }
            seg.clear();
            if c == '`' {
                return Ok((parts, i + 1));
            }
            let mut depth = 1i32;
            let mut j = i + 1;
            while j < n && depth > 0 {
                let d = cs.ch(j).unwrap();
                if d == '"' || d == '\'' {
                    let (_, j2) = read_short_string(src, j + 1, d)?;
                    j = j2;
                    continue;
                }
                if d == '{' {
                    depth += 1;
                } else if d == '}' {
                    depth -= 1;
                }
                j = cs.advance(j);
            }
            if depth > 0 {
                return err("unfinished interpolation");
            }
            parts.push(InterpPart::Expr(src[i + 1..j - 1].to_string()));
            i = j;
            continue;
        }
        if c == '\\' && i + 1 < n {
            let d = cs.ch(i + 1).unwrap();
            if d == '{' || d == '`' {
                seg.push(d);
                i += 2;
                continue;
            }
            seg.push(c);
            seg.push(d);
            i += 2;
            continue;
        }
        if c == '\n' {
            return err("unfinished interpolated string");
        }
        seg.push(c);
        i = cs.advance(i);
    }
}

fn is_name_start(c: char) -> bool {
    c == '_' || c.is_ascii_alphabetic()
}
fn is_name_char(c: char) -> bool {
    c == '_' || c.is_ascii_alphanumeric()
}
fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n' | '\u{c}' | '\u{b}')
}

const OPS: &[&str] = &[
    "...", "..=", "//=", "..", "==", "~=", "<=", ">=", "::", "+=", "-=", "*=", "/=", "%=", "^=",
    "//", "->", "-", "+", "*", "/", "%", "^", "#", "<", ">", "=", "(", ")", "{", "}", "[", "]",
    ";", ":", ",", ".", "?", "|", "&", "~", "`",
];

pub fn tokenize(src: &str) -> PResult<Vec<Tok>> {
    let cs = Chars {
        s: src,
        b: src.as_bytes(),
    };
    let n = cs.len();
    let mut toks = Vec::new();
    let mut pos = 0;
    if src.starts_with('#') {
        pos = src.find('\n').map(|p| p).unwrap_or(n);
    }
    let mut push = |kind: Tk, val: Tv, pos: usize| toks.push(Tok { kind, val, pos });
    while pos < n {
        let c = cs.ch(pos).unwrap();
        if c == '`' {
            let (parts, p2) = read_interp_string(src, pos)?;
            push(Tk::Interp, Tv::Parts(parts), pos);
            pos = p2;
            continue;
        }
        if is_ws(c) {
            pos = cs.advance(pos);
            continue;
        }
        if c == '-' && cs.ch(pos + 1) == Some('-') {
            let p = pos + 2;
            if cs.ch(p) == Some('[') {
                let mut j = p + 1;
                let mut level = 0;
                while cs.ch(j) == Some('=') {
                    level += 1;
                    j += 1;
                }
                if cs.ch(j) == Some('[') {
                    let close = format!("]{}]", "=".repeat(level));
                    pos = match src[j..].find(&close) {
                        Some(rel) => j + rel + close.len(),
                        None => n,
                    };
                    continue;
                }
            }
            pos = match src[p..].find('\n') {
                Some(rel) => p + rel + 1,
                None => n,
            };
            continue;
        }
        if is_name_start(c) {
            let mut j = pos;
            while j < n && is_name_char(cs.ch(j).unwrap()) {
                j = cs.advance(j);
            }
            let v = &src[pos..j];
            if KEYWORDS.contains(&v) {
                push(Tk::Kw, Tv::Kw(v.to_string()), pos);
            } else {
                push(Tk::Name, Tv::Name(v.to_string()), pos);
            }
            pos = j;
            continue;
        }
        if c.is_ascii_digit()
            || (c == '.' && cs.ch(pos + 1).map(|d| d.is_ascii_digit()).unwrap_or(false))
        {
            let (end, text) = scan_number(src, pos)?;
            push(Tk::Number, Tv::Num(parse_number(text.as_bytes())), pos);
            pos = end;
            continue;
        }
        if c == '[' {
            let mut j = pos + 1;
            let mut level = 0;
            while cs.ch(j) == Some('=') {
                level += 1;
                j += 1;
            }
            if cs.ch(j) == Some('[') {
                let close = format!("]{}]", "=".repeat(level));
                let start = j + 1;
                let e = match src[start..].find(&close) {
                    Some(rel) => start + rel,
                    None => return err("unfinished long string"),
                };
                let mut s = &src[start..e];
                if s.starts_with("\r\n") {
                    s = &s[2..];
                } else if s.starts_with('\n') {
                    s = &s[1..];
                }
                push(Tk::Str, Tv::Str(s.to_string()), pos);
                pos = e + close.len();
                continue;
            }
        }
        if c == '"' || c == '\'' {
            let (s, p2) = read_short_string(src, pos + 1, c)?;
            push(Tk::Str, Tv::Str(s), pos);
            pos = p2;
            continue;
        }
        let mut matched = false;
        for op in OPS {
            if src[pos..].starts_with(op) {
                push(Tk::Op, Tv::Op((*op).to_string()), pos);
                pos += op.len();
                matched = true;
                break;
            }
        }
        if !matched {
            return Err(LuaSyntaxError(format!(
                "unexpected char {:?} at {}",
                c, pos
            )));
        }
    }
    push(Tk::Eof, Tv::None, n);
    Ok(toks)
}

// By LeakD - leakd.fr

fn scan_number(src: &str, pos: usize) -> PResult<(usize, String)> {
    let cs = Chars {
        s: src,
        b: src.as_bytes(),
    };
    let n = cs.len();
    let mut i = pos;
    let at = |k: usize| cs.ch(k);
    let starts_hex = at(i) == Some('0') && matches!(at(i + 1), Some('x') | Some('X'));
    if starts_hex {
        i += 2;
        while i < n && (at(i).unwrap().is_ascii_hexdigit() || at(i) == Some('_')) {
            i += 1;
        }
        if at(i) == Some('.') {
            i += 1;
            while i < n && (at(i).unwrap().is_ascii_hexdigit() || at(i) == Some('_')) {
                i += 1;
            }
        }
        if matches!(at(i), Some('p') | Some('P')) {
            let mut j = i + 1;
            if matches!(at(j), Some('+') | Some('-')) {
                j += 1;
            }
            if at(j).map(|c| c.is_ascii_digit()).unwrap_or(false) {
                i = j;
                while i < n && at(i).unwrap().is_ascii_digit() {
                    i += 1;
                }
            }
        }
        return Ok((i, src[pos..i].to_string()));
    }
    let starts_bin = at(i) == Some('0') && matches!(at(i + 1), Some('b') | Some('B'));
    if starts_bin {
        let mut j = i + 2;
        while j < n && (at(j) == Some('0') || at(j) == Some('1') || at(j) == Some('_')) {
            j += 1;
        }
        if j > i + 2 {
            return Ok((j, src[pos..j].to_string()));
        }
    }
    if at(i).map(|c| c.is_ascii_digit()).unwrap_or(false) {
        while i < n && (at(i).unwrap().is_ascii_digit() || at(i) == Some('_')) {
            i += 1;
        }
        if at(i) == Some('.') {
            i += 1;
            while i < n && (at(i).unwrap().is_ascii_digit() || at(i) == Some('_')) {
                i += 1;
            }
        }
        if matches!(at(i), Some('e') | Some('E')) {
            let mut j = i + 1;
            if matches!(at(j), Some('+') | Some('-')) {
                j += 1;
            }
            if at(j).map(|c| c.is_ascii_digit()).unwrap_or(false) {
                i = j;
                while i < n && at(i).unwrap().is_ascii_digit() {
                    i += 1;
                }
            }
        }
        return Ok((i, src[pos..i].to_string()));
    }
    i += 1;
    while i < n && (at(i).unwrap().is_ascii_digit() || at(i) == Some('_')) {
        i += 1;
    }
    if matches!(at(i), Some('e') | Some('E')) {
        let mut j = i + 1;
        if matches!(at(j), Some('+') | Some('-')) {
            j += 1;
        }
        if at(j).map(|c| c.is_ascii_digit()).unwrap_or(false) {
            i = j;
            while i < n && at(i).unwrap().is_ascii_digit() {
                i += 1;
            }
        }
    }
    Ok((i, src[pos..i].to_string()))
}

pub struct Parser {
    pub toks: Vec<Tok>,
    pub i: usize,
    pub src: String,
}

fn compound(op: &str) -> bool {
    matches!(op, "+=" | "-=" | "*=" | "/=" | "%=" | "^=" | "..=" | "//=")
}

impl Parser {
    pub fn new(src: &str) -> PResult<Parser> {
        Ok(Parser {
            toks: tokenize(src)?,
            i: 0,
            src: src.to_string(),
        })
    }

    fn peek(&self, k: usize) -> &Tok {
        let idx = self.i + k;
        if idx < self.toks.len() {
            &self.toks[idx]
        } else {
            &self.toks[self.toks.len() - 1]
        }
    }

    fn check(&self, kind: Tk, val: Option<&str>) -> bool {
        let t = self.peek(0);
        if t.kind != kind {
            return false;
        }
        match val {
            None => true,
            Some(v) => match &t.val {
                Tv::Kw(s) | Tv::Name(s) | Tv::Op(s) => s == v,
                _ => false,
            },
        }
    }

    fn check_op(&self, v: &str) -> bool {
        matches!(self.peek(0).val, Tv::Op(ref s) if s == v)
    }
    fn check_kw(&self, v: &str) -> bool {
        matches!(self.peek(0).val, Tv::Kw(ref s) if s == v)
    }

    fn advance(&mut self) -> Tok {
        let t = self.toks[self.i].clone();
        self.i += 1;
        t
    }

    fn error<T>(&self, msg: &str) -> PResult<T> {
        let t = self.peek(0);
        let line = self.src[..t.pos.min(self.src.len())].matches('\n').count() + 1;
        Err(LuaSyntaxError(format!(
            "{} near {:?} (line {}, pos {})",
            msg, t.val, line, t.pos
        )))
    }

    fn expect_op(&mut self, v: &str) -> PResult<()> {
        if !self.check_op(v) {
            return self.error(&format!("'{}' expected", v));
        }
        self.i += 1;
        Ok(())
    }

    fn expect_kw(&mut self, v: &str) -> PResult<()> {
        if !self.check_kw(v) {
            return self.error(&format!("'{}' expected", v));
        }
        self.i += 1;
        Ok(())
    }

    fn expect_name(&mut self) -> PResult<String> {
        match &self.peek(0).val {
            Tv::Name(s) => {
                let s = s.clone();
                self.i += 1;
                Ok(s)
            }
            _ => self.error("name expected"),
        }
    }

    pub fn parse_chunk(&mut self) -> PResult<Vec<Node>> {
        let body = self.block()?;
        if !self.check(Tk::Eof, None) {
            return self.error("'<eof>' expected");
        }
        Ok(body)
    }

    fn block_follow(&self) -> bool {
        let t = self.peek(0);
        if t.kind == Tk::Eof {
            return true;
        }
        matches!(t.val, Tv::Kw(ref s) if matches!(s.as_str(), "else" | "elseif" | "end" | "until"))
    }

    fn block(&mut self) -> PResult<Vec<Node>> {
        let mut stats = Vec::new();
        while !self.block_follow() {
            if self.check_kw("return") {
                self.advance();
                let mut exprs = Vec::new();
                if !self.block_follow() && !self.check_op(";") {
                    exprs = self.exprlist()?;
                }
                if self.check_op(";") {
                    self.advance();
                }
                stats.push(Return(exprs));
                break;
            }
            if let Some(st) = self.statement()? {
                stats.push(st);
            }
        }
        Ok(stats)
    }

    fn statement(&mut self) -> PResult<Option<Node>> {
        let t = self.peek(0).clone();
        if t.kind == Tk::Op {
            if let Tv::Op(ref v) = t.val {
                if v == ";" {
                    self.i += 1;
                    return Ok(None);
                }
            }
        }
        if t.kind == Tk::Kw {
            let val = match &t.val {
                Tv::Kw(s) => s.clone(),
                _ => unreachable!(),
            };
            match val.as_str() {
                "if" => return Ok(Some(self.if_stat()?)),
                "while" => {
                    self.i += 1;
                    let cond = self.expr(0)?;
                    self.expect_kw("do")?;
                    let body = self.block()?;
                    self.expect_kw("end")?;
                    return Ok(Some(While(cond, body)));
                }
                "do" => {
                    self.i += 1;
                    let body = self.block()?;
                    self.expect_kw("end")?;
                    return Ok(Some(Do(body)));
                }
                "for" => return Ok(Some(self.for_stat()?)),
                "repeat" => {
                    self.i += 1;
                    let body = self.block()?;
                    self.expect_kw("until")?;
                    let cond = self.expr(0)?;
                    return Ok(Some(Repeat(body, cond)));
                }
                "function" => {
                    self.i += 1;
                    let n = Name(&self.expect_name()?, None);
                    let mut target = n.clone();
                    let mut is_method = false;
                    let mut fname = match &*n.k() {
                        Kind::Name { name, .. } => name.to_string(),
                        _ => unreachable!(),
                    };
                    while self.check_op(".") {
                        self.i += 1;
                        let k = self.expect_name()?;
                        target = Index(target, String(&k));
                        fname.push('.');
                        fname.push_str(&k);
                    }
                    if self.check_op(":") {
                        self.i += 1;
                        let k = self.expect_name()?;
                        target = Index(target, String(&k));
                        is_method = true;
                        fname.push(':');
                        fname.push_str(&k);
                    }
                    let f = self.funcbody(is_method)?;
                    if let Kind::Function(fd) = &mut *f.km() {
                        fd.name = Some(fname);
                    }
                    return Ok(Some(FunctionStat(target, f, is_method)));
                }
                "local" => {
                    self.i += 1;
                    if self.check_kw("function") {
                        self.i += 1;
                        let name = self.expect_name()?;
                        let f = self.funcbody(false)?;
                        if let Kind::Function(fd) = &mut *f.km() {
                            fd.name = Some(name.clone());
                        }
                        return Ok(Some(LocalFunction(&name, f)));
                    }
                    let mut names = Vec::new();
                    let mut attribs: Vec<Option<String>> = Vec::new();
                    loop {
                        names.push(self.expect_name()?);
                        if self.check_op("<") {
                            self.i += 1;
                            attribs.push(Some(self.expect_name()?));
                            self.expect_op(">")?;
                        } else {
                            attribs.push(None);
                        }
                        if self.check_op(":") {
                            self.skip_type()?;
                        }
                        if !self.check_op(",") {
                            break;
                        }
                        self.i += 1;
                    }
                    let mut exprs = Vec::new();
                    if self.check_op("=") {
                        self.i += 1;
                        exprs = self.exprlist()?;
                    }
                    let attribs = if attribs.iter().any(|a| a.is_some()) {
                        Some(attribs)
                    } else {
                        None
                    };
                    return Ok(Some(Local(names, exprs, attribs)));
                }
                "return" => return self.error("unexpected return"),
                "break" => {
                    self.i += 1;
                    return Ok(Some(Break()));
                }
                "goto" => {
                    self.i += 1;
                    let l = self.expect_name()?;
                    return Ok(Some(Goto(&l)));
                }
                _ => {}
            }
        }
        if t.kind == Tk::Op {
            if let Tv::Op(ref v) = t.val {
                if v == "::" {
                    self.i += 1;
                    let lbl = self.expect_name()?;
                    self.expect_op("::")?;
                    return Ok(Some(Label(&lbl)));
                }
            }
        }
        if t.kind == Tk::Name {
            if let Tv::Name(ref v) = t.val {
                if v == "continue" {
                    let nt = self.peek(1);
                    let ok = matches!(nt.kind, Tk::Kw | Tk::Eof)
                        || matches!(nt.val, Tv::Op(ref s) if s == ";")
                        || nt.kind == Tk::Name;
                    if ok {
                        self.i += 1;
                        return Ok(Some(Continue()));
                    }
                }
            }
        }
        let e = self.suffixedexp()?;
        if self.check_op("=") || self.check_op(",") {
            let mut targets = vec![e];
            while self.check_op(",") {
                self.i += 1;
                targets.push(self.suffixedexp()?);
            }
            self.expect_op("=")?;
            let exprs = self.exprlist()?;
            for tg in &targets {
                if !matches!(&*tg.k(), Kind::Name { .. } | Kind::Index { .. }) {
                    return self.error("syntax error (cannot assign)");
                }
            }
            return Ok(Some(Assign(targets, exprs)));
        }
        let tt = self.peek(0).clone();
        if let Tv::Op(ref op) = tt.val {
            if compound(op) {
                self.i += 1;
                let ex = self.expr(0)?;
                let opname = &op[..op.len() - 1];
                return Ok(Some(CompoundAssign(opname, e, ex)));
            }
        }
        if !matches!(&*e.k(), Kind::Call { .. } | Kind::Method { .. }) {
            return self.error("syntax error");
        }
        Ok(Some(CallStat(e)))
    }

    fn skip_type(&mut self) -> PResult<()> {
        self.i += 1;
        let mut depth = 0i32;
        loop {
            let t = self.peek(0);
            match &t.val {
                Tv::Op(v) if matches!(v.as_str(), "(" | "{" | "<") => depth += 1,
                Tv::Op(v) if matches!(v.as_str(), ")" | "}" | ">") => {
                    if depth == 0 {
                        return Ok(());
                    }
                    depth -= 1;
                }
                Tv::Op(v) if depth == 0 && matches!(v.as_str(), "," | "=") => return Ok(()),
                Tv::Kw(_) if depth == 0 => return Ok(()),
                Tv::None => return Ok(()),
                _ => {}
            }
            self.i += 1;
        }
    }

    fn if_stat(&mut self) -> PResult<Node> {
        self.i += 1;
        let mut tests = vec![self.expr(0)?];
        self.expect_kw("then")?;
        let mut blocks = vec![self.block()?];
        let mut orelse = None;
        loop {
            if self.check_kw("elseif") {
                self.i += 1;
                tests.push(self.expr(0)?);
                self.expect_kw("then")?;
                blocks.push(self.block()?);
            } else if self.check_kw("else") {
                self.i += 1;
                orelse = Some(self.block()?);
                self.expect_kw("end")?;
                break;
            } else {
                self.expect_kw("end")?;
                break;
            }
        }
        Ok(If(tests, blocks, orelse))
    }

    fn for_stat(&mut self) -> PResult<Node> {
        self.i += 1;
        let n1 = self.expect_name()?;
        if self.check_op("=") {
            self.i += 1;
            let start = self.expr(0)?;
            self.expect_op(",")?;
            let stop = self.expr(0)?;
            let mut step = None;
            if self.check_op(",") {
                self.i += 1;
                step = Some(self.expr(0)?);
            }
            self.expect_kw("do")?;
            let body = self.block()?;
            self.expect_kw("end")?;
            return Ok(NumFor(&n1, start, stop, step, body));
        }
        let mut names = vec![n1];
        while self.check_op(",") {
            self.i += 1;
            names.push(self.expect_name()?);
        }
        self.expect_kw("in")?;
        let exprs = self.exprlist()?;
        self.expect_kw("do")?;
        let body = self.block()?;
        self.expect_kw("end")?;
        Ok(GenFor(names, exprs, body))
    }

    fn funcbody(&mut self, is_method: bool) -> PResult<Node> {
        self.expect_op("(")?;
        let mut params = Vec::new();
        if is_method {
            params.push("self".to_string());
        }
        let mut is_vararg = false;
        if !self.check_op(")") {
            loop {
                if self.check_op("...") {
                    self.i += 1;
                    is_vararg = true;
                    break;
                }
                params.push(self.expect_name()?);
                if self.check_op(":") {
                    self.skip_type()?;
                }
                if !self.check_op(",") {
                    break;
                }
                self.i += 1;
            }
        }
        self.expect_op(")")?;
        let body = self.block()?;
        self.expect_kw("end")?;
        Ok(Function(params, is_vararg, body, None))
    }

    fn exprlist(&mut self) -> PResult<Vec<Node>> {
        let mut exprs = vec![self.expr(0)?];
        while self.check_op(",") {
            self.i += 1;
            exprs.push(self.expr(0)?);
        }
        Ok(exprs)
    }

    fn primaryexp(&mut self) -> PResult<Node> {
        let t = self.peek(0).clone();
        match t.val {
            Tv::Name(n) => {
                self.i += 1;
                Ok(Name(&n, None))
            }
            Tv::Op(ref v) if v == "(" => {
                self.i += 1;
                let e = self.expr(0)?;
                self.expect_op(")")?;
                Ok(Paren(e))
            }
            _ => self.error("unexpected symbol"),
        }
    }

    fn suffixedexp(&mut self) -> PResult<Node> {
        let mut e = self.primaryexp()?;
        loop {
            let t = self.peek(0).clone();
            match t.val {
                Tv::Op(ref v) => match v.as_str() {
                    "." => {
                        self.i += 1;
                        let n = self.expect_name()?;
                        e = Index(e, String(&n));
                        continue;
                    }
                    "[" => {
                        self.i += 1;
                        let k = self.expr(0)?;
                        self.expect_op("]")?;
                        e = Index(e, k);
                        continue;
                    }
                    ":" => {
                        self.i += 1;
                        let name = self.expect_name()?;
                        let args = self.callargs()?;
                        e = Method(e, &name, args);
                        continue;
                    }
                    "(" | "{" => {
                        let args = self.callargs()?;
                        e = Call(e, args);
                        continue;
                    }
                    _ => return Ok(e),
                },
                Tv::Str(ref s) => {
                    let s = s.clone();
                    self.i += 1;
                    e = Call(e, vec![String(&s)]);
                    continue;
                }
                _ => return Ok(e),
            }
        }
    }

    fn callargs(&mut self) -> PResult<Vec<Node>> {
        let t = self.peek(0).clone();
        match t.val {
            Tv::Str(s) => {
                self.i += 1;
                Ok(vec![String(&s)])
            }
            Tv::Op(ref v) if v == "{" => Ok(vec![self.table()?]),
            Tv::Op(ref v) if v == "(" => {
                self.i += 1;
                if self.check_op(")") {
                    self.i += 1;
                    return Ok(vec![]);
                }
                let args = self.exprlist()?;
                self.expect_op(")")?;
                Ok(args)
            }
            _ => self.error("function arguments expected"),
        }
    }

    fn table(&mut self) -> PResult<Node> {
        self.expect_op("{")?;
        let mut fields = Vec::new();
        while !self.check_op("}") {
            let t = self.peek(0).clone();
            if let Tv::Op(ref v) = t.val {
                if v == "[" {
                    self.i += 1;
                    let k = self.expr(0)?;
                    self.expect_op("]")?;
                    self.expect_op("=")?;
                    let val = self.expr(0)?;
                    fields.push(Field(FieldKind::Expr, Some(k), val));
                } else if v == "{" {
                    let val = self.expr(0)?;
                    fields.push(Field(FieldKind::Pos, None, val));
                } else {
                    let val = self.expr(0)?;
                    fields.push(Field(FieldKind::Pos, None, val));
                }
            } else if t.kind == Tk::Name
                && self.peek(1).kind == Tk::Op
                && matches!(self.peek(1).val, Tv::Op(ref s) if s == "=")
            {
                let name = match t.val {
                    Tv::Name(n) => n,
                    _ => unreachable!(),
                };
                self.i += 2;
                let val = self.expr(0)?;
                fields.push(Field(FieldKind::Named, Some(String(&name)), val));
            } else {
                let val = self.expr(0)?;
                fields.push(Field(FieldKind::Pos, None, val));
            }
            if self.check_op(",") || self.check_op(";") {
                self.i += 1;
            } else {
                break;
            }
        }
        self.expect_op("}")?;
        Ok(Table(fields))
    }

    fn simpleexp(&mut self) -> PResult<Node> {
        let t = self.peek(0).clone();
        match t.val {
            Tv::Num(n) => {
                self.i += 1;
                Ok(Number(n))
            }
            Tv::Str(s) => {
                self.i += 1;
                Ok(String(&s))
            }
            Tv::Parts(parts) => {
                self.i += 1;
                let mut out: Option<Node> = None;
                for p in parts {
                    let e = match p {
                        InterpPart::Text(s) => String(&s),
                        InterpPart::Expr(src) => {
                            let mut sub = Parser::new(&src)?;
                            let e = sub.expr(0)?;
                            if !sub.check(Tk::Eof, None) {
                                return sub.error("unexpected symbol in interpolation");
                            }
                            Call(Name("tostring", None), vec![e])
                        }
                    };
                    out = Some(match out {
                        None => e,
                        Some(prev) => BinOp("..", prev, e),
                    });
                }
                Ok(out.unwrap_or_else(|| String("")))
            }
            Tv::Kw(v) => match v.as_str() {
                "nil" => {
                    self.i += 1;
                    Ok(Nil())
                }
                "true" => {
                    self.i += 1;
                    Ok(TrueE())
                }
                "false" => {
                    self.i += 1;
                    Ok(FalseE())
                }
                "function" => {
                    self.i += 1;
                    self.funcbody(false)
                }
                "if" => {
                    self.i += 1;
                    let mut conds = vec![self.expr(0)?];
                    self.expect_kw("then")?;
                    let mut vals = vec![self.expr(0)?];
                    while self.check_kw("elseif") {
                        self.i += 1;
                        conds.push(self.expr(0)?);
                        self.expect_kw("then")?;
                        vals.push(self.expr(0)?);
                    }
                    self.expect_kw("else")?;
                    let orelse = self.expr(0)?;
                    Ok(IfExpr(conds, vals, orelse))
                }
                _ => self.suffixedexp(),
            },
            Tv::Op(ref v) => match v.as_str() {
                "..." => {
                    self.i += 1;
                    Ok(Vararg())
                }
                "{" => self.table(),
                _ => self.suffixedexp(),
            },
            _ => self.suffixedexp(),
        }
    }

    fn expr(&mut self, limit: i32) -> PResult<Node> {
        let t = self.peek(0).clone();
        let mut left;
        let is_un = (t.kind == Tk::Kw && matches!(&t.val, Tv::Kw(s) if s == "not"))
            || matches!(&t.val, Tv::Op(ref s) if s == "-" || s == "#");
        if is_un {
            let op = match &t.val {
                Tv::Kw(s) => s.clone(),
                Tv::Op(s) => s.clone(),
                _ => unreachable!(),
            };
            self.i += 1;
            let operand = self.expr(UNARY_PRI)?;
            if op == "-" {
                let fold = {
                    let k = operand.k();
                    match &*k {
                        Kind::Number(v) => Some(v.to_num()),
                        _ => None,
                    }
                };
                if let Some(v) = fold {
                    let nv = if v.is_zero() {
                        Num::Float(-(v.as_f64()))
                    } else {
                        v.negate()
                    };
                    left = Number(nv);
                } else {
                    left = UnOp(&op, operand);
                }
            } else {
                left = UnOp(&op, operand);
            }
        } else {
            left = self.simpleexp()?;
        }
        loop {
            let t = self.peek(0).clone();
            let binop = match &t.val {
                Tv::Op(s) | Tv::Kw(s) => {
                    let pr = bin_pri(s);
                    if pr.0 > limit && pr.0 != 0 {
                        Some((s.clone(), pr))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some((op, (_, rp))) = binop {
                self.i += 1;
                let right = self.expr(rp)?;
                left = BinOp(&op, left, right);
                continue;
            }
            if let Tv::Op(ref v) = t.val {
                if v == "::" {
                    self.skip_type()?;
                    continue;
                }
            }
            return Ok(left);
        }
    }
}

pub fn parse(src: &str) -> PResult<Vec<Node>> {
    let mut p = Parser::new(src)?;
    p.parse_chunk()
}

// Coded by prostone
