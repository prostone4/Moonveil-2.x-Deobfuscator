// prostone @ leakd.fr

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::ir::var::{var_id, var_name, FuncRef, Var};
use crate::syntax::ast::{self, FieldKind, Kind, MethodData, Node};

pub const LUA_KEYWORDS_EXTRA: &[&str] = &["continue"];

pub fn lua_keyword(s: &str) -> bool {
    ast::is_keyword(s) || LUA_KEYWORDS_EXTRA.contains(&s)
}

pub fn ident_match(s: &str) -> bool {
    let mut it = s.chars();
    match it.next() {
        Some(c) if c == '_' || c.is_ascii_alphabetic() => {}
        _ => return false,
    }
    it.all(|c| c == '_' || c.is_ascii_alphanumeric())
}

pub const CHILD_METHODS: &[&str] = &[
    "WaitForChild",
    "FindFirstChild",
    "FindFirstChildOfClass",
    "FindFirstChildWhichIsA",
    "FindFirstAncestor",
    "FindFirstAncestorOfClass",
    "FindFirstAncestorWhichIsA",
    "GetService",
];

const MAKER_PREFIXES: &[&str] = &[
    "Create", "Add", "New", "Make", "Build", "Insert", "Register", "Spawn",
];

fn signal_params(name: &str) -> Option<Vec<String>> {
    let v: &[&str] = match name {
        "PlayerAdded" | "PlayerRemoving" => &["player"],
        "CharacterAdded" | "CharacterRemoving" | "CharacterAppearanceLoaded" => &["character"],
        "ChildAdded" | "ChildRemoved" => &["child"],
        "DescendantAdded" | "DescendantRemoving" => &["descendant"],
        "Touched" | "TouchEnded" => &["hit"],
        "InputBegan" | "InputEnded" | "InputChanged" => &["input", "gameProcessed"],
        "Heartbeat" | "RenderStepped" | "PreRender" | "PreSimulation" | "PostSimulation" => {
            &["deltaTime"]
        }
        "Stepped" => &["time", "deltaTime"],
        "Changed" => &["property"],
        "AttributeChanged" => &["attribute"],
        "Chatted" => &["message"],
        "FocusLost" => &["enterPressed", "input"],
        "HealthChanged" => &["health"],
        "StateChanged" => &["oldState", "newState"],
        "MouseButton1Down" | "MouseButton1Up" => &["x", "y"],
        "OnClientEvent" | "TextChanged" | "Died" => &[],
        "Triggered" => &["player"],
        _ => return None,
    };
    Some(v.iter().map(|s| s.to_string()).collect())
}

fn callback_field(name: &str) -> Option<Vec<String>> {
    match name {
        "Callback" | "Changed" | "OnChanged" => Some(vec!["value".to_string()]),
        _ => None,
    }
}

fn item_method(name: &str) -> Option<&'static str> {
    Some(match name {
        "GetChildren" => "child",
        "GetDescendants" => "descendant",
        "GetPlayers" => "player",
        "GetTouchingParts" => "part",
        "GetPartsInPart" => "part",
        "GetTags" => "tag",
        "GetAttributes" => "value",
        "GetConnections" => "connection",
        "GetPlayingAnimationTracks" => "track",
        _ => return None,
    })
}

pub const PLAYER_FIELDS: &[&str] = &[
    "Character",
    "UserId",
    "DisplayName",
    "Team",
    "TeamColor",
    "Backpack",
    "PlayerGui",
    "AccountAge",
    "MembershipType",
    "CharacterAdded",
];
pub const CHARACTER_FIELDS: &[&str] = &[
    "Humanoid",
    "HumanoidRootPart",
    "Head",
    "Torso",
    "UpperTorso",
    "LowerTorso",
];

fn name_method(name: &str) -> Option<&'static str> {
    Some(match name {
        "FindFirstChild" | "WaitForChild" => "name",
        "FindFirstChildOfClass" | "FindFirstChildWhichIsA" | "IsA" => "className",
        "GetService" => "serviceName",
        "GetAttribute" | "SetAttribute" => "attribute",
        _ => return None,
    })
}

fn constructor_name(obj: &str, key: &str) -> Option<&'static str> {
    match (obj, key) {
        ("Color3", "fromRGB") | ("Color3", "fromHSV") => Some("color"),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Slot {
    Root,
    IfBlock(usize),
    IfElse,
    WhileBody,
    RepeatBody,
    NumForBody,
    GenForBody,
    DoBody,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ListKey {
    pub owner: u64,
    pub slot: Slot,
}

#[derive(Clone)]
pub struct BlockRef {
    pub owner: Option<Node>,
    pub slot: Slot,
}

impl BlockRef {
    pub fn root() -> BlockRef {
        BlockRef {
            owner: None,
            slot: Slot::Root,
        }
    }

    pub fn key(&self) -> ListKey {
        ListKey {
            owner: self.owner.as_ref().map(|n| n.id).unwrap_or(0),
            slot: self.slot,
        }
    }

    pub fn stats(&self) -> Vec<Node> {
        let n = match &self.owner {
            Some(n) => n,
            None => return Vec::new(),
        };
        self.stats_of(n)
    }

    fn stats_of(&self, n: &Node) -> Vec<Node> {
        let k = n.k();
        match (&*k, self.slot) {
            (Kind::If(s), Slot::IfBlock(i)) => s.blocks.get(i).cloned().unwrap_or_default(),
            (Kind::If(s), Slot::IfElse) => s.orelse.clone().unwrap_or_default(),
            (Kind::While { body, .. }, Slot::WhileBody) => body.as_ref().clone(),
            (Kind::Repeat { body, .. }, Slot::RepeatBody) => body.as_ref().clone(),
            (Kind::NumFor(s), Slot::NumForBody) => s.body.clone(),
            (Kind::GenFor(s), Slot::GenForBody) => s.body.clone(),
            (Kind::Do { body }, Slot::DoBody) => body.clone(),
            _ => Vec::new(),
        }
    }

    pub fn len(&self) -> usize {
        let n = match &self.owner {
            Some(n) => n,
            None => return 0,
        };
        let k = n.k();
        match (&*k, self.slot) {
            (Kind::If(s), Slot::IfBlock(i)) => s.blocks.get(i).map(|b| b.len()).unwrap_or(0),
            (Kind::If(s), Slot::IfElse) => s.orelse.as_ref().map(|b| b.len()).unwrap_or(0),
            (Kind::While { body, .. }, Slot::WhileBody) => body.len(),
            (Kind::Repeat { body, .. }, Slot::RepeatBody) => body.len(),
            (Kind::NumFor(s), Slot::NumForBody) => s.body.len(),
            (Kind::GenFor(s), Slot::GenForBody) => s.body.len(),
            (Kind::Do { body }, Slot::DoBody) => body.len(),
            _ => 0,
        }
    }

    pub fn get(&self, i: usize) -> Option<Node> {
        let n = match &self.owner {
            Some(n) => n,
            None => return None,
        };
        let k = n.k();
        match (&*k, self.slot) {
            (Kind::If(s), Slot::IfBlock(bi)) => s.blocks.get(bi).and_then(|b| b.get(i)).cloned(),
            (Kind::If(s), Slot::IfElse) => s.orelse.as_ref().and_then(|b| b.get(i)).cloned(),
            (Kind::While { body, .. }, Slot::WhileBody) => body.get(i).cloned(),
            (Kind::Repeat { body, .. }, Slot::RepeatBody) => body.get(i).cloned(),
            (Kind::NumFor(s), Slot::NumForBody) => s.body.get(i).cloned(),
            (Kind::GenFor(s), Slot::GenForBody) => s.body.get(i).cloned(),
            (Kind::Do { body }, Slot::DoBody) => body.get(i).cloned(),
            _ => None,
        }
    }
}

pub fn stat_blocks(s: &Node) -> Vec<BlockRef> {
    let k = s.k();
    match &*k {
        Kind::If(st) => {
            let mut out = Vec::new();
            for i in 0..st.blocks.len() {
                out.push(BlockRef {
                    owner: Some(s.clone()),
                    slot: Slot::IfBlock(i),
                });
            }
            if st.orelse.as_ref().map(|b| !b.is_empty()).unwrap_or(false) {
                out.push(BlockRef {
                    owner: Some(s.clone()),
                    slot: Slot::IfElse,
                });
            }
            out
        }
        Kind::While { .. } => vec![BlockRef {
            owner: Some(s.clone()),
            slot: Slot::WhileBody,
        }],
        Kind::Repeat { .. } => vec![BlockRef {
            owner: Some(s.clone()),
            slot: Slot::RepeatBody,
        }],
        Kind::NumFor(_) => vec![BlockRef {
            owner: Some(s.clone()),
            slot: Slot::NumForBody,
        }],
        Kind::GenFor(_) => vec![BlockRef {
            owner: Some(s.clone()),
            slot: Slot::GenForBody,
        }],
        Kind::Do { .. } => vec![BlockRef {
            owner: Some(s.clone()),
            slot: Slot::DoBody,
        }],
        Kind::LocalFunction(_) | Kind::FunctionStat { .. } => Vec::new(),
        _ => Vec::new(),
    }
}

thread_local! {
    static AST_NODES: RefCell<HashMap<usize, Node>> = RefCell::new(HashMap::new());
}

pub fn clear_ast_nodes() {
    AST_NODES.with(|m| m.borrow_mut().clear());
}

fn func_ptr(f: &FuncRef) -> usize {
    Rc::as_ptr(f) as usize
}

pub fn ast_node(f: &FuncRef) -> Option<Node> {
    AST_NODES.with(|m| m.borrow().get(&func_ptr(f)).cloned())
}

fn function_with_pvars(
    params: Vec<String>,
    is_vararg: bool,
    body: Vec<Node>,
    name: Option<String>,
    pvars: Vec<Var>,
) -> Node {
    let node = ast::Function(params, is_vararg, body, name);
    if let Kind::Function(f) = &mut *node.km() {
        f.pvars = Some(pvars);
    }
    node
}

pub fn attach_closures(funcs: &[FuncRef]) {
    let mut byk: HashMap<ast::Key, FuncRef> = HashMap::new();
    for f in funcs {
        if let Some(k) = f.borrow().key {
            byk.insert(ast::Key::Id(k), f.clone());
        }
    }
    for f in funcs {
        let body = match &f.borrow().body {
            Some(b) => b.clone(),
            None => continue,
        };
        let mut fn_ = |e: &Node| -> Option<Node> {
            let proto = match &*e.k() {
                Kind::ClosureExpr(c) => c.proto.clone(),
                _ => return None,
            };
            let c = match proto.and_then(|p| byk.get(&p).cloned()) {
                Some(c) => c,
                None => panic!("missing closure body"),
            };
            let (params, is_vararg, cbody) = {
                let cd = c.borrow();
                let body = match &cd.body {
                    Some(b) => b.clone(),
                    None => panic!("missing closure body"),
                };
                (cd.params.clone(), cd.is_vararg, body)
            };
            let names: Vec<String> = params.iter().map(|p| var_name(p)).collect();
            let node = function_with_pvars(names, is_vararg, cbody, None, params);
            AST_NODES.with(|m| {
                m.borrow_mut().insert(func_ptr(&c), node.clone());
            });
            Some(node)
        };
        crate::decompile::decomp_util::rewrite_block(&body, &mut fn_);
    }
}

fn chars_of(s: &str) -> Vec<char> {
    s.chars().collect()
}

fn is_word_char(c: char) -> bool {
    c == '_' || c.is_ascii_alphanumeric()
}

pub fn clean_ident(s: &str) -> Option<String> {
    let mut out: String = s.chars().filter(|c| is_word_char(*c)).collect();
    if out.is_empty() {
        return None;
    }
    if out
        .chars()
        .next()
        .map(|c| c.is_ascii_digit())
        .unwrap_or(false)
    {
        out.insert(0, '_');
    }
    Some(out.chars().take(40).collect())
}

pub fn lower_first(n: &str) -> String {
    if n.is_empty() {
        return n.to_string();
    }
    let cased: Vec<char> = n.chars().filter(|c| c.is_alphabetic()).collect();
    if !cased.is_empty() && cased.iter().all(|c| c.is_uppercase()) {
        return n.to_lowercase();
    }
    let cs = chars_of(n);
    let upper = |c: char| c.is_ascii_uppercase();
    let ascii_letter = |c: char| c.is_ascii_alphabetic();
    let mut best = 0usize;
    for k in (1..=cs.len()).rev() {
        if !cs[..k].iter().all(|c| upper(*c)) {
            continue;
        }
        let ok = if k == cs.len() {
            true
        } else if !ascii_letter(cs[k]) {
            true
        } else {
            upper(cs[k]) && k + 1 < cs.len() && cs[k + 1].is_ascii_lowercase()
        };
        if ok {
            best = k;
            break;
        }
    }
    if best > 0 {
        let head: String = cs[..best].iter().collect::<String>().to_lowercase();
        let tail: String = cs[best..].iter().collect();
        return head + &tail;
    }
    let mut out = String::new();
    out.extend(cs[0].to_lowercase());
    out.extend(cs[1..].iter());
    out
}

pub fn maker_match(name: &str) -> Option<String> {
    for p in MAKER_PREFIXES {
        if let Some(rest) = name.strip_prefix(p) {
            let mut it = rest.chars();
            match it.next() {
                Some(c) if c.is_ascii_uppercase() => {}
                _ => continue,
            }
            if it.all(|c| c == '_' || c.is_ascii_alphanumeric()) {
                return Some(rest.to_string());
            }
        }
    }
    None
}

// By LeakD - leakd.fr

pub fn wordy_full(s: &str) -> bool {
    fn groups_ok(c: &[char], i: usize) -> bool {
        let rest = &c[i..];
        if rest.len() <= 2 && rest.iter().all(|x| x.is_ascii_digit()) {
            return true;
        }
        if i >= c.len() {
            return false;
        }
        let ch = c[i];
        if ch == '_' || ch.is_ascii_uppercase() {
            let mut j = i + 1;
            let start = j;
            while j < c.len() && c[j].is_ascii_lowercase() {
                j += 1;
            }
            if j > start && groups_ok(c, j) {
                return true;
            }
            if ch.is_ascii_uppercase() {
                let mut j = i;
                while j < c.len() && c[j].is_ascii_uppercase() {
                    j += 1;
                }
                if j - i >= 2 {
                    for e in (i + 2)..=j {
                        if groups_ok(c, e) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }
    let c = chars_of(s);
    if c.is_empty() || !c[0].is_ascii_alphabetic() {
        return false;
    }
    let mut stops = vec![1usize];
    let mut i = 1usize;
    while i < c.len() && c[i].is_ascii_lowercase() {
        i += 1;
        stops.push(i);
    }
    stops.into_iter().any(|stop| groups_ok(&c, stop))
}

pub fn url_search(s: &str) -> Option<String> {
    let c = chars_of(s);
    (0..c.len()).find_map(|start| url_match_at(&c, start))
}

fn url_match_at(c: &[char], start: usize) -> Option<String> {
    let n = c.len();
    let mut i = start;
    if i >= n || !(c[i].is_ascii_alphabetic() || c[i] == '_') {
        return None;
    }
    let gstart = i;
    i += 1;
    while i < n && (c[i].is_ascii_alphanumeric() || c[i] == '_') {
        i += 1;
    }
    let group: String = c[gstart..i].iter().collect();
    if i < n && c[i] == '.' {
        let mut j = i + 1;
        while j < n && c[j].is_ascii_alphanumeric() {
            j += 1;
        }
        if j > i + 1 {
            i = j;
        }
    }
    if i < n && c[i] == '/' {
        i += 1;
    }
    if i == n {
        return Some(group);
    }
    if c[i] == '?' || c[i] == '#' {
        let rest = &c[i + 1..];
        let newlines: Vec<usize> = rest
            .iter()
            .enumerate()
            .filter(|(_, ch)| **ch == '\n')
            .map(|(k, _)| k)
            .collect();
        if newlines.is_empty() {
            return Some(group);
        }
        if newlines.len() == 1 && newlines[0] == rest.len() - 1 {
            return Some(group);
        }
    }
    None
}

pub fn title_full(s: &str) -> bool {
    let c = chars_of(s);
    if c.is_empty() || c.len() > 30 || !c[0].is_ascii_alphabetic() {
        return false;
    }
    c.iter().all(|ch| {
        ch.is_ascii_alphabetic()
            || ch.is_ascii_digit()
            || *ch == ' '
            || *ch == '_'
            || *ch == '\''
            || *ch == '-'
    })
}

pub fn findall_words(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    for ch in text.chars() {
        if ch.is_ascii_alphanumeric() {
            cur.push(ch);
        } else if !cur.is_empty() {
            out.push(std::mem::take(&mut cur));
        }
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

fn findall_kinds(kind: &str) -> Vec<String> {
    let c = chars_of(kind);
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < c.len() {
        if c[i].is_ascii_uppercase() {
            let start = i;
            i += 1;
            while i < c.len() && (c[i].is_ascii_lowercase() || c[i].is_ascii_digit()) {
                i += 1;
            }
            out.push(c[start..i].iter().collect());
        } else {
            i += 1;
        }
    }
    out
}

fn split_alpha_digits(s: &str) -> (String, String) {
    let base: String = s.chars().take_while(|c| c.is_ascii_alphabetic()).collect();
    let rest: String = s.chars().skip(base.chars().count()).collect();
    (base, rest)
}

fn digits_only(s: &str) -> bool {
    s.chars().all(|c| c.is_ascii_digit())
}

fn alias_placeholder(n: &str) -> bool {
    let (base, rest) = split_alpha_digits(n);
    digits_only(&rest)
        && matches!(
            base.as_str(),
            "v" | "tbl" | "arg" | "func" | "str" | "num" | "flag"
        )
}

fn item_placeholder(n: &str) -> bool {
    let (base, rest) = split_alpha_digits(n);
    digits_only(&rest) && matches!(base.as_str(), "v" | "tbl" | "arg")
}

fn generic_placeholder(s: &str) -> bool {
    let (base, rest) = split_alpha_digits(s);
    digits_only(&rest)
        && matches!(
            base.as_str(),
            "v" | "tbl" | "arg" | "func" | "str" | "num" | "flag" | "tmp" | "temp"
        )
}

fn has_two_letters(s: &str) -> bool {
    let c = chars_of(s);
    c.windows(2)
        .any(|w| w[0].is_ascii_alphabetic() && w[1].is_ascii_alphabetic())
}

pub fn meaningful_ident(text: &str) -> bool {
    text.chars().count() <= 40
        && ident_match(text)
        && !lua_keyword(text)
        && has_two_letters(text)
        && !generic_placeholder(text)
}

pub fn camel(text: &str) -> Option<String> {
    let text = text.trim();
    if !title_full(text) {
        return None;
    }
    let words = findall_words(text);
    if words.is_empty() || words.len() > 4 {
        return None;
    }
    let mut out = lower_first(&words[0]);
    for w in &words[1..] {
        let mut cs = w.chars();
        if let Some(first) = cs.next() {
            out.extend(first.to_uppercase());
            out.extend(cs);
        }
    }
    if ident_match(&out) {
        Some(out)
    } else {
        None
    }
}

fn as_string(n: &Node) -> Option<String> {
    match &*n.k() {
        Kind::Str(s) => Some(s.to_string()),
        _ => None,
    }
}

fn unparen(mut e: Node) -> Node {
    loop {
        let next = match &*e.k() {
            Kind::Paren { expr } => Some(expr.clone()),
            _ => None,
        };
        match next {
            Some(n) => e = n,
            None => return e,
        }
    }
}

fn global_name(e: &Node, name: &str) -> bool {
    let e = unparen(e.clone());
    let r = match &*e.k() {
        Kind::Name { name: n, var: None } => &**n == name,
        _ => false,
    };
    r
}

fn global_name_of(e: &Node) -> Option<String> {
    match &*e.k() {
        Kind::Name { name, var: None } => Some(name.to_string()),
        _ => None,
    }
}

fn name_any_of(e: &Node) -> Option<String> {
    match &*e.k() {
        Kind::Name { name, .. } => Some(name.to_string()),
        _ => None,
    }
}

fn getgenv_call(e: &Node) -> bool {
    let e = unparen(e.clone());
    let r = match &*e.k() {
        Kind::Call { func, args } => args.is_empty() && global_name(func, "getgenv"),
        _ => false,
    };
    r
}

fn environment_expr(e: &Node) -> bool {
    let e = unparen(e.clone());
    if getgenv_call(&e) {
        return true;
    }
    let (op, left, right) = match &*e.k() {
        Kind::BinOp { op, left, right } => (*op, left.clone(), right.clone()),
        _ => return false,
    };
    if op == "or" && global_name(&right, "_G") {
        let left = unparen(left);
        if getgenv_call(&left) {
            return true;
        }
        let r = if let Kind::BinOp {
            op: o,
            left: l2,
            right: r2,
        } = &*left.k()
        {
            *o == "and" && global_name(l2, "getgenv") && getgenv_call(r2)
        } else {
            false
        };
        if r {
            return true;
        }
    }
    false
}

fn method_parts(e: &Node) -> Option<(Node, String, Vec<Node>)> {
    match &*e.k() {
        Kind::Method(d) => Some((d.obj.clone(), d.name.clone(), d.args.clone())),
        _ => None,
    }
}

fn call_parts(e: &Node) -> Option<(Node, Vec<Node>)> {
    match &*e.k() {
        Kind::Call { func, args } => Some((func.clone(), args.as_ref().clone())),
        _ => None,
    }
}

fn index_parts(e: &Node) -> Option<(Node, Node)> {
    match &*e.k() {
        Kind::Index { obj, key } => Some((obj.clone(), key.clone())),
        _ => None,
    }
}

fn final_name(n: &Node) -> Option<String> {
    match &*n.k() {
        Kind::Name { name, var } => match var {
            Some(v) => names_lookup(v),
            None => Some(name.to_string()),
        },
        _ => None,
    }
}

pub fn url_name(e: &Node) -> Option<String> {
    let mut cur = e.clone();
    loop {
        let next = match &*cur.k() {
            Kind::Paren { expr } => Some(expr.clone()),
            _ => None,
        };
        match next {
            Some(n) => cur = n,
            None => break,
        }
    }
    if let Kind::Method(d) = &*cur.k() {
        let MethodData { name, args, .. } = &**d;
        if (name == "HttpGet" || name == "HttpGetAsync") && !args.is_empty() {
            let a = args[0].clone();
            if let Kind::Str(s) = &*a.k() {
                let text = s.trim();
                if let Some(n) = url_search(text) {
                    return url_filter(n);
                }
            }
            return None;
        }
    } else if let Kind::Call { func, args } = &*cur.k() {
        if !args.is_empty() {
            if let Kind::Index { key, .. } = &*func.k() {
                if let Kind::Str(s) = &*key.k() {
                    if s.as_ref() == "HttpGet"
                        || s.as_ref() == "HttpGetAsync"
                        || s.as_ref() == "request"
                    {
                        if let Kind::Str(sv) = &*args.last().unwrap().k() {
                            if let Some(n) = url_search(sv.trim()) {
                                return url_filter(n);
                            }
                        }
                    }
                }
            }
        }
    }
    if let Kind::Str(s) = &*cur.k() {
        if let Some(n) = url_search(s.trim()) {
            return url_filter(n);
        }
    }
    None
}

fn url_filter(n: String) -> Option<String> {
    let low = n.to_lowercase();
    let excluded =
        ["main", "source", "raw", "init", "script", "loader", "index"].contains(&low.as_str());
    if !excluded && wordy_full(&n) && n.chars().any(|c| "aeiouyAEIOUY".contains(c)) {
        clean_ident(&n)
    } else {
        None
    }
}

pub fn alias_name(e: &Node, names: &HashMap<u64, String>) -> Option<String> {
    let var = match &*e.k() {
        Kind::Name { var, .. } => var.clone(),
        _ => return None,
    };
    let n = match &var {
        Some(v) => names.get(&var_id(&v)).cloned(),
        None => match &*e.k() {
            Kind::Name { name, .. } => Some(name.to_string()),
            _ => None,
        },
    }?;
    if n.is_empty() || !ident_match(&n) || alias_placeholder(&n) {
        return None;
    }
    if n == "_G" || n == "_ENV" {
        return Some("env".to_string());
    }
    let low = lower_first(&n);
    Some(if low != n { low } else { format!("{}Ref", n) })
}

// Coded by prostone

thread_local! {
    static NAMES: RefCell<Option<Rc<RefCell<HashMap<u64, String>>>>> = RefCell::new(None);
}

pub fn clear_names() {
    NAMES.with(|cell| *cell.borrow_mut() = None);
}

fn names_lookup(v: &Var) -> Option<String> {
    NAMES.with(|cell| {
        let rc = cell.borrow().clone();
        rc.and_then(|m| m.borrow().get(&var_id(v)).cloned())
    })
}

pub fn suggest_name(e: &Node) -> Option<String> {
    if let Kind::Paren { expr } = &*e.k() {
        return suggest_name(expr);
    }
    if environment_expr(e) {
        return Some("env".to_string());
    }
    if let Some((obj, name, args)) = method_parts(e) {
        if CHILD_METHODS.contains(&name.as_str()) {
            if let Some(sv) = args.first().and_then(as_string) {
                return clean_ident(&sv);
            }
        }
        if name == "Clone" {
            return suggest_name(&obj);
        }
        if name == "GetAttribute" || name == "GetPropertyChangedSignal" {
            if let Some(sv) = args.first().and_then(as_string) {
                if let Some(n) = clean_ident(&sv) {
                    let mut l = lower_first(&n);
                    if name == "GetPropertyChangedSignal" {
                        l.push_str("Changed");
                    }
                    return Some(l);
                }
            }
        }
        if name.starts_with("Get") && name.chars().count() > 3 {
            return clean_ident(&name[3..]);
        }
        if name == "Connect" {
            return Some("connection".to_string());
        }
        if name == "HttpGet" || name == "HttpGetAsync" {
            return Some("response".to_string());
        }
        if name == "Create" && matches!(&*obj.k(), Kind::Name { .. }) {
            if let Some(on) = final_name(&obj) {
                if on.ends_with("Service") && on.chars().count() > 7 {
                    let cut = on.chars().count() - 7;
                    let prefix: String = on.chars().take(cut).collect();
                    return Some(lower_first(&prefix));
                }
            }
        }
        if let Some(kind) = maker_match(&name) {
            let suffix = findall_kinds(&kind)
                .last()
                .cloned()
                .unwrap_or_else(|| kind.clone());
            if let Some(sv) = args.first().and_then(as_string) {
                if let Some(base) = camel(&sv) {
                    if base.to_lowercase().ends_with(&suffix.to_lowercase()) {
                        return Some(base);
                    }
                    return Some(format!("{}{}", base, suffix));
                }
            }
            return Some(kind);
        }
        return None;
    }
    if let Some((func, args)) = call_parts(e) {
        if let Some((ffunc, fargs)) = call_parts(&func) {
            if let Some(nm) = global_name_of(&ffunc) {
                if (nm == "loadstring" || nm == "load") && !fargs.is_empty() {
                    return Some(url_name(&fargs[0]).unwrap_or_else(|| "module".to_string()));
                }
            }
        }
        if let Some(nm) = global_name_of(&func) {
            if nm == "loadstring" || nm == "load" {
                return Some("chunk".to_string());
            }
            if nm == "require" {
                if !args.is_empty() {
                    if let Some(n) = suggest_name(&args[0]) {
                        return Some(n);
                    }
                }
                return Some("module".to_string());
            }
            if nm == "tostring" {
                return Some("str".to_string());
            }
            if nm == "tonumber" {
                return Some("num".to_string());
            }
        }
        if let Some((obj, key)) = index_parts(&func) {
            let objname = global_name_of(&obj);
            if let Some(on) = &objname {
                if on == "Instance" && as_string(&key).as_deref() == Some("new") && !args.is_empty()
                {
                    if let Some(sv) = as_string(&args[0]) {
                        return clean_ident(&sv).map(|n| lower_first(&n));
                    }
                }
            }
            if let Some(kv) = as_string(&key) {
                if let Some(on) = &objname {
                    if let Some(known) = constructor_name(on, &kv) {
                        return Some(known.to_string());
                    }
                    if kv == "new" && ident_match(on) {
                        return Some(lower_first(on));
                    }
                }
            }
        }
        return None;
    }
    if let Some((_obj, key)) = index_parts(e) {
        if let Some(kv) = as_string(&key) {
            if ident_match(&kv) {
                return Some(kv);
            }
        }
    }
    let k = e.k();
    match &*k {
        Kind::Function(_) => Some("func".to_string()),
        Kind::Table(fields) => {
            let mut kinds: HashSet<Option<String>> = HashSet::new();
            for ast::Field(_fk, _k, v) in fields {
                let m = match &*v.k() {
                    Kind::Method(d) => maker_match(&d.name),
                    _ => None,
                };
                kinds.insert(m);
            }
            if fields.len() >= 2 && kinds.len() == 1 && !kinds.contains(&None) {
                let kind = kinds.into_iter().next().unwrap().unwrap();
                return Some(format!("{}s", kind));
            }
            Some("tbl".to_string())
        }
        Kind::Str(_) => Some("str".to_string()),
        Kind::Number(_) => Some("num".to_string()),
        Kind::TrueE | Kind::FalseE => Some("flag".to_string()),
        _ => None,
    }
}

fn usage_names(body: &[Node], pvars: &[Var]) -> HashMap<u64, String> {
    let params: HashSet<u64> = pvars.iter().map(var_id).collect();
    let mut found: HashMap<u64, String> = HashMap::new();

    fn note(found: &mut HashMap<u64, String>, params: &HashSet<u64>, v: Option<&Var>, name: &str) {
        if let Some(v) = v {
            let id = var_id(v);
            if params.contains(&id)
                && !found.contains_key(&id)
                && !name.is_empty()
                && ident_match(name)
                && !lua_keyword(name)
            {
                found.insert(id, name.to_string());
            }
        }
    }

    for n in ast::walk_block(body) {
        let k = n.k();
        match &*k {
            Kind::Assign { targets, exprs } if targets.len() == exprs.len() => {
                for (tg, e) in targets.iter().zip(exprs.iter()) {
                    if let Kind::Name { var, .. } = &*e.k() {
                        if let Kind::Index { key, .. } = &*tg.k() {
                            if let Some(kv) = as_string(key) {
                                if ident_match(&kv) {
                                    note(&mut found, &params, var.as_ref(), &lower_first(&kv));
                                }
                            }
                        }
                    }
                }
            }
            Kind::Index { obj, key } => {
                if let Kind::Name { var: Some(v), .. } = &*obj.k() {
                    if params.contains(&var_id(v)) {
                        if let Some(kv) = as_string(key) {
                            if PLAYER_FIELDS.contains(&kv.as_str()) {
                                note(&mut found, &params, Some(v), "player");
                            } else if CHARACTER_FIELDS.contains(&kv.as_str()) {
                                note(&mut found, &params, Some(v), "character");
                            }
                        }
                    }
                }
            }
            Kind::Method(d) => {
                let MethodData { obj, name, args } = &**d;
                if let Kind::Name { var: Some(v), .. } = &*obj.k() {
                    if params.contains(&var_id(v))
                        && (name == "FindFirstChild" || name == "WaitForChild")
                    {
                        if let Some(sv) = args.first().and_then(as_string) {
                            if CHARACTER_FIELDS.contains(&sv.as_str()) {
                                note(&mut found, &params, Some(v), "character");
                            }
                        }
                    }
                }
                if let Some(nm) = name_method(name) {
                    if let Some(first) = args.first() {
                        if let Kind::Name { var, .. } = &*first.k() {
                            note(&mut found, &params, var.as_ref(), nm);
                        }
                    }
                }
            }
            Kind::Call { func, args } => {
                if let Some((obj, key)) = index_parts(func) {
                    if global_name(&obj, "Instance") && as_string(&key).as_deref() == Some("new") {
                        if let Some(first) = args.first() {
                            if let Kind::Name { var, .. } = &*first.k() {
                                note(&mut found, &params, var.as_ref(), "className");
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    found
}

pub fn param_hints(main_body: &[Node]) -> HashMap<u64, Vec<String>> {
    let mut hints: HashMap<u64, Vec<String>> = HashMap::new();
    let mut called: HashSet<String> = HashSet::new();
    let mut global_self = false;
    for n in ast::walk_block(main_body) {
        match &*n.k() {
            Kind::Method(d) => {
                called.insert(d.name.clone());
            }
            Kind::Name { name, var: None } if &**name == "self" => global_self = true,
            _ => {}
        }
    }
    for n in ast::walk_block(main_body) {
        let k = n.k();
        match &*k {
            Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                if global_self {
                    continue;
                }
                let is_target = match &*targets[0].k() {
                    Kind::Index { key, .. } => match &*key.k() {
                        Kind::Str(s) => called.contains(s.as_ref()),
                        _ => false,
                    },
                    _ => false,
                };
                let is_func = match &*exprs[0].k() {
                    Kind::Function(f) => f.pvars.as_ref().map(|p| !p.is_empty()).unwrap_or(false),
                    _ => false,
                };
                if is_target && is_func {
                    hints.insert(exprs[0].id, vec!["self".to_string()]);
                }
            }
            Kind::Method(d) => {
                let MethodData { name, args, obj } = &**d;
                if (name == "Connect" || name == "Once" || name == "ConnectParallel")
                    && !args.is_empty()
                {
                    if let Kind::Function(_) = &*args[0].k() {
                        if let Kind::Index { key, .. } = &*obj.k() {
                            if let Kind::Str(s) = &*key.k() {
                                if let Some(h) = signal_params(s.as_ref()) {
                                    hints.insert(args[0].id, h);
                                }
                            }
                        }
                    }
                }
            }
            Kind::Table(fields) => {
                for ast::Field(kind, key, v) in fields {
                    if *kind == FieldKind::Pos {
                        continue;
                    }
                    if !matches!(&*v.k(), Kind::Function(_)) {
                        continue;
                    }
                    if let Some(kv) = key.as_ref().and_then(as_string) {
                        if let Some(h) = callback_field(&kv) {
                            hints.insert(v.id, h);
                        }
                    }
                }
            }
            Kind::Call { func, args } => {
                if let Some((obj, key)) = index_parts(func) {
                    if global_name(&obj, "table") && as_string(&key).as_deref() == Some("sort") {
                        if args.len() == 2 && matches!(&*args[1].k(), Kind::Function(_)) {
                            hints.insert(args[1].id, vec!["a".to_string(), "b".to_string()]);
                        }
                    }
                }
            }
            _ => {}
        }
    }
    hints
}

pub fn multi_names(exprs: &[Node], n: usize) -> Option<Vec<String>> {
    if exprs.len() != 1 || n < 2 {
        return None;
    }
    let (func, _args) = call_parts(&exprs[0])?;
    let name = global_name_of(&func)?;
    match name.as_str() {
        "pcall" | "xpcall" => {
            if n == 2 {
                Some(vec!["ok".to_string(), "result".to_string()])
            } else {
                let mut out = vec!["ok".to_string()];
                for _ in 1..n {
                    out.push("result".to_string());
                }
                Some(out)
            }
        }
        "next" => Some(vec!["k".to_string(), "v".to_string()]),
        _ => None,
    }
}

fn singular(name: &str) -> Option<String> {
    if !name.is_empty()
        && name.chars().count() > 3
        && name.ends_with('s')
        && !name.ends_with("ss")
        && ident_match(name)
    {
        let mut s: String = name.chars().collect();
        s.pop();
        Some(s)
    } else {
        None
    }
}

pub fn item_name(exprs: &[Node], names: &HashMap<u64, String>) -> Option<String> {
    let e = exprs.first()?;
    let (func, args) = call_parts(e)?;
    if args.is_empty() {
        return None;
    }
    let name = name_any_of(&func)?;
    if name != "pairs" && name != "ipairs" {
        return None;
    }
    let c = &args[0];
    if let Some((_obj, cname, _cargs)) = method_parts(c) {
        if let Some(m) = item_method(&cname) {
            return Some(m.to_string());
        }
        if cname.starts_with("Get") && cname.chars().count() > 4 {
            return singular(&lower_first(&cname[3..]));
        }
        return None;
    }
    if let Kind::Name { name: n, var } = &*c.k() {
        let n = match var {
            Some(v) => names.get(&var_id(v)).cloned(),
            None => Some(n.to_string()),
        };
        return match n {
            Some(n) if !n.is_empty() && !item_placeholder(&n) => singular(&n),
            _ => None,
        };
    }
    if let Some((_obj, key)) = index_parts(c) {
        if let Some(kv) = as_string(&key) {
            return singular(&lower_first(&kv));
        }
    }
    None
}

// Made by LeakD

fn bindings(n: &Node) -> Vec<(Option<Var>, Option<Node>)> {
    let k = n.k();
    let mut out = Vec::new();
    match &*k {
        Kind::Local(l) if !l.exprs.is_empty() => {
            let vars = l.vars.clone().unwrap_or_default();
            for (i, v) in vars.iter().enumerate() {
                let e = if l.exprs.len() == vars.len() {
                    Some(l.exprs[i].clone())
                } else {
                    None
                };
                out.push((Some(v.clone()), e));
            }
        }
        Kind::LocalFunction(s) => {
            if let Some(v) = s.vars.as_ref().and_then(|v| v.first()) {
                out.push((Some(v.clone()), Some(s.func.clone())));
            }
        }
        Kind::Assign { targets, exprs } => {
            for (i, tg) in targets.iter().enumerate() {
                if let Kind::Name { var, .. } = &*tg.k() {
                    let e = if exprs.len() == targets.len() {
                        Some(exprs[i].clone())
                    } else {
                        None
                    };
                    out.push((var.clone(), e));
                }
            }
        }
        Kind::FunctionStat { target, func, .. } => {
            if let Kind::Name { var, .. } = &*target.k() {
                out.push((var.clone(), Some(func.clone())));
            }
        }
        Kind::CompoundAssign { target, .. } => {
            if let Kind::Name { var, .. } = &*target.k() {
                out.push((var.clone(), None));
            }
        }
        Kind::NumFor(s) => {
            for v in s.vars.clone().unwrap_or_default() {
                out.push((Some(v), None));
            }
        }
        Kind::GenFor(s) => {
            for v in s.vars.clone().unwrap_or_default() {
                out.push((Some(v), None));
            }
        }
        Kind::Function(f) => {
            for v in f.pvars.clone().unwrap_or_default() {
                out.push((Some(v), None));
            }
        }
        _ => {}
    }
    out
}

fn instance_new(e: &Option<Node>) -> bool {
    let e = match e {
        Some(e) => unparen(e.clone()),
        None => return false,
    };
    let (func, args) = match call_parts(&e) {
        Some(x) => x,
        None => return false,
    };
    let (obj, key) = match index_parts(&func) {
        Some(x) => x,
        None => return false,
    };
    global_name(&obj, "Instance")
        && as_string(&key).as_deref() == Some("new")
        && !args.is_empty()
        && as_string(&args[0]).is_some()
}

struct VarTable<T> {
    order: Vec<(Var, T)>,
    index: HashMap<u64, usize>,
}

impl<T: Default> VarTable<T> {
    fn new() -> VarTable<T> {
        VarTable {
            order: Vec::new(),
            index: HashMap::new(),
        }
    }

    fn entry(&mut self, v: &Var) -> &mut T {
        let id = var_id(v);
        if let Some(pos) = self.index.get(&id) {
            return &mut self.order[*pos].1;
        }
        self.order.push((v.clone(), T::default()));
        let pos = self.order.len() - 1;
        self.index.insert(id, pos);
        &mut self.order[pos].1
    }

    fn get(&self, v: &Var) -> Option<&T> {
        self.index.get(&var_id(v)).map(|pos| &self.order[*pos].1)
    }
}

pub fn binding_hints(body: &[Node]) -> HashMap<u64, String> {
    let mut writes: VarTable<Vec<Option<Node>>> = VarTable::new();
    let mut exports: VarTable<HashSet<Option<String>>> = VarTable::new();
    let mut instance_names: VarTable<HashSet<Option<String>>> = VarTable::new();

    fn export(
        exports: &mut VarTable<HashSet<Option<String>>>,
        key: Option<&Node>,
        value: Option<&Node>,
    ) {
        let value = value.map(|v| unparen(v.clone()));
        if let Some(value) = &value {
            if let Kind::Name { var: Some(v), .. } = &*value.k() {
                let name = key.and_then(as_string).filter(|k| meaningful_ident(k));
                exports.entry(v).insert(name);
            }
        }
    }

    fn instance_name(
        instance_names: &mut VarTable<HashSet<Option<String>>>,
        target: &Node,
        value: Option<&Node>,
    ) {
        let (obj, key) = match index_parts(target) {
            Some(x) => x,
            None => return,
        };
        let var = match &*obj.k() {
            Kind::Name { var: Some(v), .. } => v.clone(),
            _ => return,
        };
        let key_is_string = as_string(&key);
        if key_is_string.is_none() || key_is_string.as_deref() == Some("Name") {
            let mut name = value.and_then(as_string).filter(|v| meaningful_ident(v));
            if key_is_string.is_none() {
                name = None;
            }
            instance_names.entry(&var).insert(name);
        }
    }

    for n in ast::walk_block(body) {
        for (v, e) in bindings(&n) {
            if let Some(v) = v {
                writes.entry(&v).push(e.map(|x| unparen(x)));
            }
        }
        let k = n.k();
        match &*k {
            Kind::Table(fields) => {
                for ast::Field(kind, key, value) in fields {
                    if *kind != FieldKind::Pos {
                        export(&mut exports, key.as_ref(), Some(value));
                    }
                }
            }
            Kind::Assign { targets, exprs } => {
                let exact = targets.len() == exprs.len();
                for (i, target) in targets.iter().enumerate() {
                    let value = if exact { exprs.get(i) } else { None };
                    if let Kind::Index { key, .. } = &*target.k() {
                        export(&mut exports, Some(key), value);
                        instance_name(&mut instance_names, target, value);
                    }
                }
                if !exact
                    && targets
                        .iter()
                        .any(|tg| matches!(&*tg.k(), Kind::Index { .. }))
                {
                    for value in exprs.iter() {
                        export(&mut exports, None, Some(value));
                    }
                }
            }
            Kind::CompoundAssign { target, .. } => {
                instance_name(&mut instance_names, target, None);
            }
            Kind::FunctionStat { target, func, .. } => {
                instance_name(&mut instance_names, target, Some(func));
            }
            _ => {}
        }
    }

    let mut hints: HashMap<u64, String> = HashMap::new();
    for (v, keys) in &exports.order {
        let values = writes.get(v).cloned().unwrap_or_default();
        if keys.len() == 1 && !keys.contains(&None) && values.len() == 1 {
            if let Some(val) = &values[0] {
                if matches!(&*val.k(), Kind::Function(_)) {
                    let name = keys.iter().next().unwrap().clone().unwrap();
                    hints.insert(var_id(v), name);
                }
            }
        }
    }

    let mut blocks: Vec<Vec<Node>> = vec![body.to_vec()];
    for n in ast::walk_block(body) {
        if let Kind::Function(f) = &*n.k() {
            blocks.push(f.body.clone());
        } else {
            for br in stat_blocks(&n) {
                blocks.push(br.stats());
            }
        }
    }
    for stats in blocks {
        for pair in stats.windows(2) {
            let (before, after) = (&pair[0], &pair[1]);
            if !matches!(&*before.k(), Kind::Local(_) | Kind::Assign { .. }) {
                continue;
            }
            let (a_targets, a_exprs) = match &*after.k() {
                Kind::Assign { targets, exprs } => (targets.clone(), exprs.clone()),
                _ => continue,
            };
            if a_targets.len() != 1 || a_exprs.len() != 1 {
                continue;
            }
            let bs = bindings(before);
            if bs.len() != 1 {
                continue;
            }
            let (bv, value) = &bs[0];
            let v = match bv {
                Some(v) => v.clone(),
                None => continue,
            };
            let target = &a_targets[0];
            let name = &a_exprs[0];
            let writes_len = writes.get(&v).map(|w| w.len()).unwrap_or(0);
            let target_is_index = match &*target.k() {
                Kind::Index { obj, key } => match &*obj.k() {
                    Kind::Name { var: Some(ov), .. } => {
                        var_id(ov) == var_id(&v) && as_string(key).as_deref() == Some("Name")
                    }
                    _ => false,
                },
                _ => false,
            };
            let name_str = as_string(name).filter(|s| meaningful_ident(s));
            let matches_names = match &name_str {
                Some(ns) => instance_names
                    .get(&v)
                    .map(|s| s.len() == 1 && s.contains(&Some(ns.clone())))
                    .unwrap_or(false),
                None => false,
            };
            if writes_len == 1 && instance_new(value) && target_is_index && matches_names {
                let ns = name_str.unwrap();
                hints.insert(var_id(&v), lower_first(&ns));
            }
        }
    }
    hints
}

fn declared_in(body: &[Node], pvars: &[Var]) -> HashSet<u64> {
    let mut out: HashSet<u64> = pvars.iter().map(var_id).collect();
    for n in ast::walk_block(body) {
        let k = n.k();
        match &*k {
            Kind::Local(l) => {
                for v in l.vars.clone().unwrap_or_default() {
                    out.insert(var_id(&v));
                }
            }
            Kind::LocalFunction(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    out.insert(var_id(&v));
                }
            }
            Kind::NumFor(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    out.insert(var_id(&v));
                }
            }
            Kind::GenFor(s) => {
                for v in s.vars.clone().unwrap_or_default() {
                    out.insert(var_id(&v));
                }
            }
            Kind::Function(f) => {
                for v in f.pvars.clone().unwrap_or_default() {
                    out.insert(var_id(&v));
                }
            }
            _ => {}
        }
    }
    out
}

fn is_expr_kind(k: &Kind) -> bool {
    matches!(
        k,
        Kind::Nil
            | Kind::TrueE
            | Kind::FalseE
            | Kind::Number(_)
            | Kind::Str(_)
            | Kind::Vararg
            | Kind::Function(_)
            | Kind::Table(_)
            | Kind::BinOp { .. }
            | Kind::UnOp { .. }
            | Kind::Name { .. }
            | Kind::Index { .. }
            | Kind::Call { .. }
            | Kind::Method { .. }
            | Kind::Paren { .. }
            | Kind::IfExpr { .. }
            | Kind::MultiRef { .. }
            | Kind::SelectN { .. }
            | Kind::ClosureExpr(_)
    )
}

fn take_name(
    base: Option<String>,
    used: &mut HashSet<String>,
    counters: &mut HashMap<String, i64>,
) -> String {
    if base.as_deref() == Some("_") {
        return "_".to_string();
    }
    let mut base = base.unwrap_or_default();
    if base.is_empty() || !ident_match(&base) || lua_keyword(&base) {
        base = "v".to_string();
    }
    if !used.contains(&base) && base != "v" {
        used.insert(base.clone());
        return base;
    }
    let mut k = *counters.get(&base).unwrap_or(&0);
    loop {
        k += 1;
        let cand = format!("{}{}", base, k);
        if !used.contains(&cand) {
            counters.insert(base.clone(), k);
            used.insert(cand.clone());
            return cand;
        }
    }
}

struct NamesGuard;

impl Drop for NamesGuard {
    fn drop(&mut self) {
        NAMES.with(|c| *c.borrow_mut() = None);
    }
}

struct Processor<'a> {
    reserved: &'a HashSet<String>,
    refcount: &'a HashMap<u64, usize>,
    binding_hints: &'a HashMap<u64, String>,
    param_hints: &'a HashMap<u64, Vec<String>>,
    names: Rc<RefCell<HashMap<u64, String>>>,
}

impl<'a> Processor<'a> {
    fn set_name(&self, v: &Var, n: String) {
        self.names.borrow_mut().insert(var_id(v), n);
    }

    fn has_name(&self, v: &Var) -> bool {
        self.names.borrow().contains_key(&var_id(v))
    }

    fn base_name(&self, v: &Var, e: Option<&Node>) -> Option<String> {
        if let Some(n) = self.binding_hints.get(&var_id(v)) {
            return Some(n.clone());
        }
        if let Some(e) = e {
            if let Some(n) = suggest_name(e) {
                return Some(n);
            }
            let names = self.names.borrow();
            return alias_name(&unparen(e.clone()), &names);
        }
        None
    }

    fn process(&mut self, body: &[Node], pvars: &[Var], fn_node: Option<&Node>) {
        let decl = declared_in(body, pvars);
        let mut refs: HashSet<u64> = HashSet::new();
        for n in ast::walk_block(body) {
            if let Kind::Name { var: Some(v), .. } = &*n.k() {
                refs.insert(var_id(v));
            }
        }
        let mut captured_names: HashSet<String> = HashSet::new();
        for id in &refs {
            if !decl.contains(id) {
                if let Some(n) = self.names.borrow().get(id) {
                    captured_names.insert(n.clone());
                }
            }
        }
        let mut used: HashSet<String> = self.reserved.clone();
        used.extend(captured_names.iter().cloned());
        let mut counters: HashMap<String, i64> = HashMap::new();

        let hint: Vec<String> = fn_node
            .and_then(|n| self.param_hints.get(&n.id).cloned())
            .unwrap_or_default();
        let usage = if !pvars.is_empty() {
            usage_names(body, pvars)
        } else {
            HashMap::new()
        };
        for (i, v) in pvars.iter().enumerate() {
            if self.has_name(v) {
                continue;
            }
            let vid = var_id(v);
            if i == 0 && hint.first().map(|s| s == "self").unwrap_or(false) {
                let n = if captured_names.contains("self") {
                    take_name(Some("self".to_string()), &mut used, &mut counters)
                } else {
                    "self".to_string()
                };
                self.set_name(v, n);
            } else if self.refcount.get(&vid).copied().unwrap_or(0) == 0 {
                self.set_name(v, "_".to_string());
            } else if i < hint.len() && !hint[i].is_empty() {
                let base = hint[i].clone();
                let n = take_name(Some(base), &mut used, &mut counters);
                self.set_name(v, n);
            } else if let Some(u) = usage.get(&vid) {
                let base = u.clone();
                let n = take_name(Some(base), &mut used, &mut counters);
                self.set_name(v, n);
            } else {
                let base = if pvars.len() > 1 {
                    format!("arg{}", i + 1)
                } else {
                    "arg".to_string()
                };
                let n = take_name(Some(base), &mut used, &mut counters);
                self.set_name(v, n);
            }
        }
        let mut nested: Vec<Node> = Vec::new();
        let mut pending: Vec<Var> = Vec::new();
        self.visit(body, &mut pending, &mut nested, &mut used, &mut counters);
        let left: Vec<Var> = pending.into_iter().filter(|v| !self.has_name(v)).collect();
        if !left.is_empty() {
            let left_ids: HashSet<u64> = left.iter().map(var_id).collect();
            let mut first: HashMap<u64, (Option<Node>, Option<String>)> = HashMap::new();
            let mut stack: Vec<Node> = body.iter().rev().cloned().collect();
            while let Some(n) = stack.pop() {
                let mut ch = n.k().children();
                ch.reverse();
                stack.extend(ch);
                let (targets, values) = match &*n.k() {
                    Kind::Assign { targets, exprs } => ((**targets).clone(), (**exprs).clone()),
                    Kind::FunctionStat { target, func, .. } => {
                        (vec![target.clone()], vec![func.clone()])
                    }
                    _ => continue,
                };
                let multi = multi_names(&values, targets.len());
                for (i, tg) in targets.iter().enumerate() {
                    if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                        let id = var_id(v);
                        if left_ids.contains(&id) && !first.contains_key(&id) {
                            let e = if targets.len() == values.len() {
                                Some(values[i].clone())
                            } else {
                                None
                            };
                            let m = multi.as_ref().and_then(|m| m.get(i).cloned());
                            first.insert(id, (e, m));
                        }
                    }
                }
            }
            for v in left {
                let (e, m) = first.get(&var_id(&v)).cloned().unwrap_or((None, None));
                let base = m.or_else(|| self.base_name(&v, e.as_ref()));
                let n = take_name(base, &mut used, &mut counters);
                self.set_name(&v, n);
            }
        }
        for fn_ in nested {
            let (fbody, fpvars) = match &*fn_.k() {
                Kind::Function(f) => (f.body.clone(), f.pvars.clone().unwrap_or_default()),
                _ => continue,
            };
            self.process(&fbody, &fpvars, Some(&fn_));
        }
    }

    fn visit_exprs(&mut self, node: &Node, nested: &mut Vec<Node>) {
        let mut stack = vec![node.clone()];
        while let Some(x) = stack.pop() {
            if matches!(&*x.k(), Kind::Function(_)) {
                nested.push(x);
                continue;
            }
            let mut ch = x.k().children();
            ch.reverse();
            stack.extend(ch);
        }
    }

    fn visit(
        &mut self,
        stats: &[Node],
        pending: &mut Vec<Var>,
        nested: &mut Vec<Node>,
        used: &mut HashSet<String>,
        counters: &mut HashMap<String, i64>,
    ) {
        for st in stats {
            {
                let sk = st.k();
                if let Kind::Local(l) = &*sk {
                    let vars = l.vars.clone().unwrap_or_default();
                    if l.exprs.is_empty() && !vars.is_empty() {
                        for v in vars {
                            if !self.has_name(&v) {
                                pending.push(v);
                            }
                        }
                        continue;
                    }
                }
            }
            let is_assign = matches!(&*st.k(), Kind::Assign { .. });
            let is_fstat = matches!(&*st.k(), Kind::FunctionStat { .. });
            if !pending.is_empty() && (is_assign || is_fstat) {
                let (targets, values) = match &*st.k() {
                    Kind::Assign { targets, exprs } => ((**targets).clone(), (**exprs).clone()),
                    Kind::FunctionStat { target, func, .. } => {
                        (vec![target.clone()], vec![func.clone()])
                    }
                    _ => (Vec::new(), Vec::new()),
                };
                let multi = multi_names(&values, targets.len());
                for (i, tg) in targets.iter().enumerate() {
                    if let Kind::Name { var: Some(v), .. } = &*tg.k() {
                        let id = var_id(v);
                        let is_pending = pending.iter().any(|x| var_id(x) == id);
                        if is_pending && !self.has_name(v) {
                            let e = if values.len() == targets.len() {
                                Some(values[i].clone())
                            } else {
                                None
                            };
                            let base = match (&multi, multi.as_ref().map(|m| i < m.len())) {
                                (Some(m), Some(true)) => Some(m[i].clone()),
                                _ => self.base_name(v, e.as_ref()),
                            };
                            let n = take_name(base, used, counters);
                            self.set_name(v, n);
                        }
                    }
                }
            }
            let local_vars = match &*st.k() {
                Kind::Local(l) => {
                    let vars = l.vars.clone().unwrap_or_default();
                    if l.exprs.is_empty() && !vars.is_empty() {
                        None
                    } else {
                        Some((vars, l.exprs.clone()))
                    }
                }
                _ => None,
            };
            if let Some((vars, exprs)) = local_vars {
                let multi = multi_names(&exprs, vars.len());
                for (i, v) in vars.iter().enumerate() {
                    if self.has_name(v) {
                        continue;
                    }
                    let e = if exprs.len() == vars.len() {
                        Some(&exprs[i])
                    } else {
                        None
                    };
                    let vid = var_id(v);
                    if self.refcount.get(&vid).copied().unwrap_or(0) == 0 {
                        self.set_name(v, "_".to_string());
                    } else if let Some(m) = &multi {
                        let base = m.get(i).cloned();
                        let n = take_name(base, used, counters);
                        self.set_name(v, n);
                    } else {
                        let base = self.base_name(v, e);
                        let n = take_name(base, used, counters);
                        self.set_name(v, n);
                    }
                }
                for e in &exprs {
                    self.visit_exprs(e, nested);
                }
                continue;
            }
            let local_func = match &*st.k() {
                Kind::LocalFunction(lf) => Some((
                    lf.vars.as_ref().and_then(|v| v.first()).cloned(),
                    lf.func.clone(),
                )),
                _ => None,
            };
            if let Some((v, func)) = local_func {
                if let Some(v) = v {
                    if !self.has_name(&v) {
                        let base = self.base_name(&v, Some(&func));
                        let n = take_name(base, used, counters);
                        self.set_name(&v, n);
                    }
                }
                nested.push(func);
                continue;
            }
            let numfor_vars = match &*st.k() {
                Kind::NumFor(s) => Some(s.vars.clone().unwrap_or_default()),
                _ => None,
            };
            if let Some(vars) = numfor_vars {
                if let Some(v) = vars.first() {
                    let n = if self.refcount.get(&var_id(v)).copied().unwrap_or(0) != 0 {
                        take_name(Some("i".to_string()), used, counters)
                    } else {
                        "_".to_string()
                    };
                    self.set_name(v, n);
                }
            }
            let genfor_vars = match &*st.k() {
                Kind::GenFor(s) => Some((s.exprs.clone(), s.vars.clone().unwrap_or_default())),
                _ => None,
            };
            if let Some((exprs, vars)) = genfor_vars {
                let mut hint_name: Option<String> = None;
                if let Some(first) = exprs.first() {
                    if let Some((func, _args)) = call_parts(first) {
                        hint_name = name_any_of(&func);
                    }
                }
                let mut base = if hint_name.as_deref() == Some("ipairs") {
                    vec!["i".to_string(), "v".to_string()]
                } else {
                    vec!["k".to_string(), "v".to_string()]
                };
                if let Some(item) = item_name(&exprs, &self.names.borrow()) {
                    base[1] = item;
                }
                for (i, v) in vars.iter().enumerate() {
                    let n = if self.refcount.get(&var_id(v)).copied().unwrap_or(0) != 0 {
                        let b = base.get(i).cloned().unwrap_or_else(|| "v".to_string());
                        take_name(Some(b), used, counters)
                    } else {
                        "_".to_string()
                    };
                    self.set_name(v, n);
                }
            }
            let children: Vec<Node> = {
                let sk = st.k();
                let mut out = Vec::new();
                for c in sk.children() {
                    if is_expr_kind(&c.k()) {
                        out.push(c);
                    }
                }
                out
            };
            let blocks = stat_blocks(st);
            for c in &children {
                self.visit_exprs(c, nested);
            }
            for br in blocks {
                let stats = br.stats();
                self.visit(&stats, pending, nested, used, counters);
            }
        }
    }
}

// by prostone

enum Change {
    None,
    Name(String),
    LocalNames(Vec<String>),
    LocalFunc(String),
    NumForVar(String),
    GenForNames(Vec<String>),
    Params(Vec<String>),
}

pub fn assign_names(main_body: &[Node]) -> HashMap<u64, String> {
    let mut fix_global = |n: &Node| -> Option<Node> {
        if let Kind::Name { name, var: None } = &*n.k() {
            if !ast::is_ident(name) {
                return Some(ast::Index(ast::Name("_G", None), ast::String(&**name)));
            }
        }
        None
    };
    crate::decompile::decomp_util::rewrite_block(main_body, &mut fix_global);

    let mut reserved: HashSet<String> = ast::KEYWORDS.iter().map(|s| s.to_string()).collect();
    reserved.extend(LUA_KEYWORDS_EXTRA.iter().map(|s| s.to_string()));
    for n in ast::walk_block(main_body) {
        if let Kind::Name { name, var: None } = &*n.k() {
            reserved.insert(name.to_string());
        }
    }
    for k in [
        "self",
        "arg",
        "_G",
        "_ENV",
        "getfenv",
        "setfenv",
        "game",
        "workspace",
        "script",
    ] {
        reserved.insert(k.to_string());
    }

    let names: Rc<RefCell<HashMap<u64, String>>> = Rc::new(RefCell::new(HashMap::new()));
    let binding_hints = binding_hints(main_body);
    let mut refcount: HashMap<u64, usize> = HashMap::new();
    for n in ast::walk_block(main_body) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            *refcount.entry(var_id(v)).or_insert(0) += 1;
        }
    }
    let param_hints = param_hints(main_body);

    NAMES.with(|c| *c.borrow_mut() = Some(names.clone()));
    let _guard = NamesGuard;
    let mut proc = Processor {
        reserved: &reserved,
        refcount: &refcount,
        binding_hints: &binding_hints,
        param_hints: &param_hints,
        names: names.clone(),
    };
    proc.process(main_body, &[], None);
    drop(_guard);

    for n in ast::walk_block(main_body) {
        let change = {
            let k = n.k();
            match &*k {
                Kind::Name { var: Some(v), .. } => match names.borrow().get(&var_id(v)) {
                    Some(name) => Change::Name(name.clone()),
                    None => Change::None,
                },
                Kind::Local(l) => match &l.vars {
                    Some(vars) => Change::LocalNames(
                        vars.iter()
                            .map(|v| {
                                names
                                    .borrow()
                                    .get(&var_id(v))
                                    .cloned()
                                    .unwrap_or_else(|| var_name(v))
                            })
                            .collect(),
                    ),
                    None => Change::None,
                },
                Kind::LocalFunction(lf) => match lf.vars.as_ref().and_then(|v| v.first()) {
                    Some(v) => match names.borrow().get(&var_id(v)) {
                        Some(name) => Change::LocalFunc(name.clone()),
                        None => Change::None,
                    },
                    None => Change::None,
                },
                Kind::NumFor(s) => match s.vars.as_ref().and_then(|v| v.first()) {
                    Some(v) => match names.borrow().get(&var_id(v)) {
                        Some(name) => Change::NumForVar(name.clone()),
                        None => Change::None,
                    },
                    None => Change::None,
                },
                Kind::GenFor(s) => match &s.vars {
                    Some(vars) => Change::GenForNames(
                        vars.iter()
                            .map(|v| {
                                names
                                    .borrow()
                                    .get(&var_id(v))
                                    .cloned()
                                    .unwrap_or_else(|| var_name(v))
                            })
                            .collect(),
                    ),
                    None => Change::None,
                },
                Kind::Function(f) => match &f.pvars {
                    Some(vars) => Change::Params(
                        vars.iter()
                            .map(|v| {
                                names
                                    .borrow()
                                    .get(&var_id(v))
                                    .cloned()
                                    .unwrap_or_else(|| var_name(v))
                            })
                            .collect(),
                    ),
                    None => Change::None,
                },
                _ => Change::None,
            }
        };
        match change {
            Change::None => {}
            Change::Name(name) => {
                if let Kind::Name { name: slot, .. } = &mut *n.km() {
                    *slot = name.into();
                }
            }
            Change::LocalNames(new) => {
                if let Kind::Local(l) = &mut *n.km() {
                    l.names = new;
                }
            }
            Change::LocalFunc(name) => {
                if let Kind::LocalFunction(lf) = &mut *n.km() {
                    lf.name = name;
                }
            }
            Change::NumForVar(name) => {
                if let Kind::NumFor(s) = &mut *n.km() {
                    s.var = name;
                }
            }
            Change::GenForNames(new) => {
                if let Kind::GenFor(s) = &mut *n.km() {
                    s.names = new;
                }
            }
            Change::Params(new) => {
                if let Kind::Function(f) = &mut *n.km() {
                    f.params = new;
                }
            }
        }
    }
    let out = names.borrow().clone();
    out
}

// Powered by LeakD
