// LeakD deobfuscator - leakd.fr

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

use crate::common::py::Int128;
use crate::common::py::Num;
use crate::decompile::decomp_util::stat_defs;
use crate::ir::var::{same_var, var_id, FuncRef, Var};
use crate::syntax::ast::{is_ident, walk, Field, FieldKind, Key, Kind, Node};

pub fn _refs_var(e: &Node, var: &Var) -> bool {
    for n in walk(e) {
        if let Kind::Name { var: Some(v), .. } = &*n.k() {
            if same_var(v, var) {
                return true;
            }
        }
    }
    false
}

#[derive(Clone, Default)]
pub struct Captures {
    pub captured: HashSet<u64>,
    pub closure_captures: HashMap<Option<Key>, HashSet<u64>>,
}

impl Captures {
    pub fn from_func(f: &FuncRef) -> Captures {
        let fd = f.borrow();
        let captured: HashSet<u64> = fd
            .webvars
            .iter()
            .filter(|w| w.borrow().info.as_ref().map_or(false, |i| i.captured))
            .map(|w| var_id(w))
            .collect();
        let mut closure_captures = HashMap::new();
        for (k, vs) in &fd.closure_captures {
            closure_captures.insert(Some(Key::Id(*k)), vs.iter().map(|v| var_id(v)).collect());
        }
        Captures {
            captured,
            closure_captures,
        }
    }
}

pub fn _closure_captures(
    e: &Node,
    closure_captures: &HashMap<Option<Key>, HashSet<u64>>,
    var: &Var,
) -> bool {
    let id = var_id(var);
    for n in walk(e) {
        if let Kind::ClosureExpr(c) = &*n.k() {
            if let Some(caps) = closure_captures.get(&c.proto) {
                if caps.contains(&id) {
                    return true;
                }
            }
            if let Some(ups) = &c.upvals {
                if ups.iter().any(|u| same_var(u, var)) {
                    return true;
                }
            }
        }
    }
    false
}

#[derive(Clone, Debug)]
pub enum TableKey {
    Num(Num),
    Str(String),
    Other(u64),
}

fn num_as_exact_i128(n: Num) -> Option<i128> {
    match n {
        Num::Int(i) => Some((i).to_i128()),
        Num::Float(f) => {
            let limit = 2f64.powi(127);
            if f.is_finite() && f.fract() == 0.0 && f >= -limit && f < limit {
                Some(f as i128)
            } else {
                None
            }
        }
    }
}

fn num_key_eq(a: Num, b: Num) -> bool {
    match (num_as_exact_i128(a), num_as_exact_i128(b)) {
        (Some(x), Some(y)) => x == y,
        _ => match (a, b) {
            (Num::Float(x), Num::Float(y)) => x == y,
            _ => false,
        },
    }
}

impl PartialEq for TableKey {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (TableKey::Num(a), TableKey::Num(b)) => num_key_eq(*a, *b),
            (TableKey::Str(a), TableKey::Str(b)) => a == b,
            (TableKey::Other(a), TableKey::Other(b)) => a == b,
            _ => false,
        }
    }
}
impl Eq for TableKey {}

impl Hash for TableKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            TableKey::Num(n) => {
                0u8.hash(state);
                match num_as_exact_i128(*n) {
                    Some(i) => {
                        0u8.hash(state);
                        i.hash(state);
                    }
                    None => {
                        1u8.hash(state);
                        match n {
                            Num::Float(f) => f.to_bits().hash(state),
                            Num::Int(i) => i.hash(state),
                        }
                    }
                }
            }
            TableKey::Str(s) => {
                1u8.hash(state);
                s.hash(state);
            }
            TableKey::Other(i) => {
                2u8.hash(state);
                i.hash(state);
            }
        }
    }
}

pub fn table_key(key: &Node) -> TableKey {
    match &*key.k() {
        Kind::Number(n) => TableKey::Num(n.to_num()),
        Kind::Str(s) => TableKey::Str(s.to_string()),
        _ => TableKey::Other(key.id),
    }
}

pub fn _array_key(key: &Node) -> Option<i64> {
    match &*key.k() {
        Kind::Number(n) => array_key_num(n.to_num()),
        _ => None,
    }
}

fn array_key_num(n: Num) -> Option<i64> {
    match n {
        Num::Int(i) => {
            if (1..(1i128 << 26)).contains(&i) {
                Some((i).to_i128() as i64)
            } else {
                None
            }
        }
        Num::Float(f) => {
            if !f.is_finite() || f.trunc() != f {
                return None;
            }
            if f >= 1.0 && f < 16777216.0 {
                Some(f as i64)
            } else {
                None
            }
        }
    }
}

pub fn _ceil_pow2(n: i64) -> i64 {
    if n <= 0 {
        return 0;
    }
    let bits = 64 - ((n - 1) as u64).leading_zeros() as i64;
    1i64 << bits
}

fn bit_length(n: i64) -> usize {
    if n <= 0 {
        0
    } else {
        64 - (n as u64).leading_zeros() as usize
    }
}

pub struct LuauLayout {
    pub asize: i64,
    pub keys: HashSet<TableKey>,
    pub hcap: i64,
}

impl LuauLayout {
    pub fn new(npos: i64, keyed: Vec<TableKey>) -> LuauLayout {
        let mut keys = HashSet::new();
        for i in 1..=npos {
            keys.insert(TableKey::Num(Num::Int(Int128::from_i128(i as i128))));
        }
        for k in &keyed {
            keys.insert(k.clone());
        }
        let hcap = _ceil_pow2(keyed.len() as i64);
        LuauLayout {
            asize: npos,
            keys,
            hcap,
        }
    }

    fn _int(k: &TableKey) -> Option<i64> {
        match k {
            TableKey::Num(n) => array_key_num(*n),
            _ => None,
        }
    }

    fn _hashed(&self) -> i64 {
        let mut n = 0;
        for k in &self.keys {
            match Self::_int(k) {
                None => n += 1,
                Some(i) => {
                    if i > self.asize {
                        n += 1;
                    }
                }
            }
        }
        n
    }

    pub fn after(&mut self, key: &TableKey) -> i64 {
        let saved = (self.asize, self.keys.clone(), self.hcap);
        self.insert(key.clone());
        let asize = self.asize;
        self.asize = saved.0;
        self.keys = saved.1;
        self.hcap = saved.2;
        asize
    }

    pub fn insert(&mut self, key: TableKey) {
        let ik = Self::_int(&key);
        if self.keys.contains(&key)
            || ik.map_or(false, |i| i <= self.asize)
            || self._hashed() < self.hcap
        {
            self.keys.insert(key);
            return;
        }
        let mut all = self.keys.clone();
        all.insert(key.clone());
        let ints: Vec<i64> = all.iter().filter_map(Self::_int).collect();
        let mut nums = [0usize; 64];
        for i in &ints {
            let b = bit_length(i - 1);
            if b < nums.len() {
                nums[b] += 1;
            }
        }
        let narray = ints.len();
        let mut n = 0i64;
        let mut na = 0usize;
        let mut a = 0usize;
        let mut i = 0usize;
        let mut two = 1usize;
        while two / 2 < narray {
            let c = nums.get(i).copied().unwrap_or(0);
            if c > 0 {
                a += c;
                if a > two / 2 {
                    n = two as i64;
                    na = a;
                }
            }
            if a == narray {
                break;
            }
            i += 1;
            two *= 2;
        }
        let mut nh = self.keys.len() as i64 + 1 - na as i64;

        let adjust = |layout: &LuauLayout, mut size: i64| {
            let tbound = layout.hcap > 0 || size < layout.asize;
            while Some(size + 1) == ik
                || (tbound
                    && layout
                        .keys
                        .contains(&TableKey::Num(Num::Int(Int128::from_i128(
                            (size + 1) as i128,
                        )))))
            {
                size += 1;
            }
            size
        };
        let mut nadj = adjust(self, n);
        let extra = nadj - n;
        if extra != 0 {
            nh -= extra;
            nadj = adjust(self, nadj + extra);
        }
        self.keys.insert(key);
        self.asize = nadj;
        self.hcap = _ceil_pow2(nh);
    }
}

pub fn keys_numeric(keys: &HashSet<TableKey>) -> bool {
    keys.iter().any(|k| matches!(k, TableKey::Num(_)))
}

pub fn _is_field_store(s: &Node, t: &Var) -> bool {
    match &*s.k() {
        Kind::Assign { targets, exprs } => {
            targets.len() == exprs.len()
                && targets.iter().all(|tg| match &*tg.k() {
                    Kind::Index { obj, key } => {
                        matches!(&*obj.k(), Kind::Name { var: Some(v), .. } if same_var(v, t))
                            && matches!(&*key.k(), Kind::Number(_) | Kind::Str(_))
                    }
                    _ => false,
                })
        }
        _ => false,
    }
}

pub fn _ctor_reads(tbl: &Node, captured: &HashSet<u64>) -> Option<HashSet<u64>> {
    let k = tbl.k();
    let fields = match &*k {
        Kind::Table(fields) => fields,
        _ => return None,
    };
    let mut out = HashSet::new();
    for Field(kind, key, value) in fields {
        if *kind == FieldKind::Expr {
            let lit = match key {
                Some(k) => matches!(
                    &*k.k(),
                    Kind::Number(_) | Kind::Str(_) | Kind::TrueE | Kind::FalseE
                ),
                None => false,
            };
            if !lit {
                return None;
            }
        }
        match &*value.k() {
            Kind::Name { var: Some(v), .. } => {
                let id = var_id(v);
                if captured.contains(&id) {
                    return None;
                }
                out.insert(id);
            }
            Kind::Number(_) | Kind::Str(_) | Kind::TrueE | Kind::FalseE => {}
            _ => return None,
        }
    }
    Some(out)
}

pub fn _split_ctor_out(s: &Node, captured: &HashSet<u64>) -> Option<Vec<Node>> {
    let sk = s.k();
    let (targets, exprs) = match &*sk {
        Kind::Assign { targets, exprs } => (targets, exprs),
        _ => return None,
    };
    if targets.len() < 2 || targets.len() != exprs.len() {
        return None;
    }
    for i in 0..targets.len() {
        let tg = &targets[i];
        let e = &exprs[i];
        let tv = match &*tg.k() {
            Kind::Name { var: Some(v), .. } => v.clone(),
            _ => continue,
        };
        if !matches!(&*e.k(), Kind::Table(_)) || captured.contains(&var_id(&tv)) {
            continue;
        }
        let reads = match _ctor_reads(e, captured) {
            Some(r) => r,
            None => continue,
        };
        let mut others: Vec<Node> = Vec::with_capacity(targets.len() - 1);
        for (j, x) in targets.iter().enumerate() {
            if j != i {
                others.push(x.clone());
            }
        }
        let mut bad = false;
        for x in &others {
            if let Kind::Name { var: Some(v), .. } = &*x.k() {
                if same_var(v, &tv) || reads.contains(&var_id(v)) {
                    bad = true;
                    break;
                }
            }
        }
        if bad {
            continue;
        }
        for x in &others {
            if !matches!(&*x.k(), Kind::Name { .. }) && _refs_var(x, &tv) {
                bad = true;
                break;
            }
        }
        if bad {
            continue;
        }
        let rest: Vec<Node> = exprs
            .iter()
            .enumerate()
            .filter(|(j, _)| *j != i)
            .map(|(_, x)| x.clone())
            .collect();
        return Some(vec![
            crate::syntax::ast::Assign(others, rest),
            crate::syntax::ast::Assign(vec![tg.clone()], vec![e.clone()]),
        ]);
    }
    None
}

// LeakD | leakd.fr

fn num_sort_cmp(a: Num, b: Num) -> Ordering {
    match (a, b) {
        (Num::Int(x), Num::Int(y)) => x.cmp(&y),
        (Num::Float(x), Num::Float(y)) => x.partial_cmp(&y).unwrap_or(Ordering::Equal),
        (Num::Int(i), Num::Float(f)) => cmp_int_float((i).to_i128(), f),
        (Num::Float(f), Num::Int(i)) => cmp_int_float((i).to_i128(), f).reverse(),
    }
}

fn cmp_int_float(i: i128, f: f64) -> Ordering {
    if f.is_nan() {
        return Ordering::Equal;
    }
    let limit = 2f64.powi(127);
    if f >= limit {
        return Ordering::Less;
    }
    if f < -limit {
        return Ordering::Greater;
    }
    let fl = f.floor() as i128;
    match i.cmp(&fl) {
        Ordering::Equal => {
            if f > fl as f64 {
                Ordering::Less
            } else {
                Ordering::Equal
            }
        }
        o => o,
    }
}

pub fn _split_const_multi(s: &Node, t: &Var) -> Option<Vec<Node>> {
    let sk = s.k();
    let (targets, exprs) = match &*sk {
        Kind::Assign { targets, exprs } => (targets, exprs),
        _ => return None,
    };
    if targets.len() < 2 || targets.len() != exprs.len() {
        return None;
    }
    let mut seen = HashSet::new();
    for (tg, e) in targets.iter().zip(exprs.iter()) {
        let tgk = tg.k();
        let (obj, key) = match &*tgk {
            Kind::Index { obj, key } => (obj, key),
            _ => return None,
        };
        match &*obj.k() {
            Kind::Name { var: Some(v), .. } if same_var(v, t) => {}
            _ => return None,
        }
        if !matches!(&*key.k(), Kind::Number(_) | Kind::Str(_)) {
            return None;
        }
        let ok = match &*e.k() {
            Kind::Number(_) | Kind::Str(_) | Kind::TrueE | Kind::FalseE => true,
            Kind::Name { var: Some(v), .. } => !same_var(v, t) && &*v.borrow().kind != "upval",
            _ => false,
        };
        if !ok {
            return None;
        }
        if !seen.insert(table_key(key)) {
            return None;
        }
    }
    let pairs: Vec<(&Node, &Node)> = targets.iter().zip(exprs.iter()).collect();
    let mut nums: Vec<(&Node, &Node)> = pairs
        .iter()
        .filter(|(tg, _)| matches!(&*tg.k(), Kind::Index { key, .. } if matches!(&*key.k(), Kind::Number(_))))
        .copied()
        .collect();
    nums.sort_by(|a, b| {
        let ka = match &*a.0.k() {
            Kind::Index { key, .. } => match &*key.k() {
                Kind::Number(n) => n.to_num(),
                _ => Num::Int(Int128::from_i128(0)),
            },
            _ => Num::Int(Int128::from_i128(0)),
        };
        let kb = match &*b.0.k() {
            Kind::Index { key, .. } => match &*key.k() {
                Kind::Number(n) => n.to_num(),
                _ => Num::Int(Int128::from_i128(0)),
            },
            _ => Num::Int(Int128::from_i128(0)),
        };
        num_sort_cmp(ka, kb)
    });
    let strs: Vec<(&Node, &Node)> = pairs
        .iter()
        .filter(|(tg, _)| matches!(&*tg.k(), Kind::Index { key, .. } if matches!(&*key.k(), Kind::Str(_))))
        .copied()
        .collect();
    Some(
        nums.into_iter()
            .chain(strs)
            .map(|(tg, e)| crate::syntax::ast::Assign(vec![tg.clone()], vec![e.clone()]))
            .collect(),
    )
}

fn key_number(key: &Node) -> Option<Num> {
    match &*key.k() {
        Kind::Number(n) => Some(n.to_num()),
        _ => None,
    }
}

fn num_eq_i64(n: Num, i: i64) -> bool {
    match n {
        Num::Int(a) => a == i as i128,
        Num::Float(f) => f == i as f64,
    }
}

fn num_ge_i64(n: Num, i: i64) -> bool {
    match n {
        Num::Int(a) => a >= i as i128,
        Num::Float(f) => f >= i as f64,
    }
}

fn num_le_i64(n: Num, i: i64) -> bool {
    match n {
        Num::Int(a) => a <= i as i128,
        Num::Float(f) => f <= i as f64,
    }
}

fn field_store_parts(s: &Node, t: &Var) -> Option<(Node, Node)> {
    let sk = s.k();
    let (targets, exprs) = match &*sk {
        Kind::Assign { targets, exprs } => (targets, exprs),
        _ => return None,
    };
    if targets.len() != 1 || exprs.len() != 1 {
        return None;
    }
    let tk = targets[0].k();
    let (obj, key) = match &*tk {
        Kind::Index { obj, key } => (obj, key),
        _ => return None,
    };
    match &*obj.k() {
        Kind::Name { var: Some(v), .. } if same_var(v, t) => {}
        _ => return None,
    }
    if !matches!(&*key.k(), Kind::Number(_) | Kind::Str(_)) {
        return None;
    }
    Some((key.clone(), exprs[0].clone()))
}

fn wrap_multi(v: &Node) -> Node {
    match &*v.k() {
        Kind::Call { .. } | Kind::Method { .. } | Kind::Vararg => {
            crate::syntax::ast::Paren(v.clone())
        }
        _ => v.clone(),
    }
}

fn push_field(tbl: &Node, kind: FieldKind, key: Option<Node>, value: Node) {
    let mut k = tbl.km();
    if let Kind::Table(fields) = &mut *k {
        fields.push(Field(kind, key, value));
    }
}

fn push_pos_with_holes(tbl: &Node, holes: i64, value: Node) {
    let nil = crate::syntax::ast::Nil();
    let mut k = tbl.km();
    if let Kind::Table(fields) = &mut *k {
        for _ in 0..holes.max(0) {
            fields.push(Field(FieldKind::Pos, None, nil.clone()));
        }
        fields.push(Field(FieldKind::Pos, None, value));
    }
}

fn replace_one(stats: &mut Vec<Node>, i: usize, new: Vec<Node>) {
    stats.remove(i);
    for (off, n) in new.into_iter().enumerate() {
        stats.insert(i + off, n);
    }
}

fn fold_block(
    stats: &mut Vec<Node>,
    captured: &HashSet<u64>,
    closure_captures: &HashMap<Option<Key>, HashSet<u64>>,
) -> bool {
    let mut changed = false;
    let mut i = 0usize;
    while i < stats.len() {
        let mut st = stats[i].clone();
        if let Some(split) = _split_ctor_out(&st, captured) {
            replace_one(stats, i, split);
            st = stats[i].clone();
            changed = true;
        }
        let (t, tbl) = match &*st.k() {
            Kind::Assign { targets, exprs } if targets.len() == 1 && exprs.len() == 1 => {
                match (&*targets[0].k(), &*exprs[0].k()) {
                    (Kind::Name { var: Some(tv), .. }, Kind::Table(_)) => {
                        (tv.clone(), exprs[0].clone())
                    }
                    _ => {
                        i += 1;
                        continue;
                    }
                }
            }
            _ => {
                i += 1;
                continue;
            }
        };
        if captured.contains(&var_id(&t)) {
            i += 1;
            continue;
        }
        let (mut npos, mut keys_set, mut multi_done, mut layout) = {
            let k = tbl.k();
            let fields = match &*k {
                Kind::Table(fields) => fields,
                _ => unreachable!(),
            };
            let npos = fields
                .iter()
                .filter(|Field(kind, _, _)| *kind == FieldKind::Pos)
                .count() as i64;
            let mut keys_set = HashSet::new();
            for Field(kind, key, _) in fields {
                if *kind != FieldKind::Pos {
                    if let Some(key) = key {
                        if matches!(&*key.k(), Kind::Number(_) | Kind::Str(_)) {
                            keys_set.insert(table_key(key));
                        }
                    }
                }
            }
            let multi_done = match fields.last() {
                Some(Field(FieldKind::Pos, _, v)) => matches!(
                    &*v.k(),
                    Kind::MultiRef { .. } | Kind::Vararg | Kind::Call { .. } | Kind::Method { .. }
                ),
                _ => false,
            };
            let layout = if multi_done {
                None
            } else {
                let keyed: Vec<TableKey> = fields
                    .iter()
                    .filter(|Field(kind, _, _)| *kind != FieldKind::Pos)
                    .map(|Field(_, key, _)| match key {
                        Some(k) => table_key(k),
                        None => TableKey::Other(0),
                    })
                    .collect();
                Some(LuauLayout::new(npos, keyed))
            };
            (npos, keys_set, multi_done, layout)
        };
        let mut j = i + 1;
        while j < stats.len() {
            let mut s2 = stats[j].clone();
            if let Kind::Close { var } = &*s2.k() {
                let is_t = matches!(&*var.k(), Kind::Name { var: Some(v), .. } if same_var(v, &t));
                if !is_t {
                    j += 1;
                    continue;
                }
            }
            if let Some(split) = _split_const_multi(&s2, &t) {
                replace_one(stats, j, split);
                s2 = stats[j].clone();
            }
            if let Some((key, v)) = field_store_parts(&s2, &t) {
                let kv = table_key(&key);
                if _refs_var(&v, &t)
                    || _closure_captures(&v, closure_captures, &t)
                    || keys_set.contains(&kv)
                {
                    break;
                }
                if matches!(&*v.k(), Kind::Nil) {
                    break;
                }
                let mut folded = false;
                if let Some(gap) = _array_key(&key) {
                    if gap > npos + 1 && !keys_numeric(&keys_set) {
                        let l = match layout.as_mut() {
                            Some(l) => l,
                            None => break,
                        };
                        let asize = l.after(&kv);
                        if asize >= gap && !multi_done {
                            let value = wrap_multi(&v);
                            push_pos_with_holes(&tbl, gap - npos - 1, value);
                            npos = gap;
                            l.insert(kv.clone());
                            stats.remove(j);
                            changed = true;
                            folded = true;
                        } else if asize != npos {
                            break;
                        }
                    }
                }
                if folded {
                    continue;
                }
                let next_key = match key_number(&key) {
                    Some(n) => num_eq_i64(n, npos + 1),
                    None => false,
                };
                if next_key && !multi_done && !keys_numeric(&keys_set) {
                    let value = wrap_multi(&v);
                    push_field(&tbl, FieldKind::Pos, None, value);
                    npos += 1;
                } else {
                    if let Some(n) = key_number(&key) {
                        if num_ge_i64(n, 1) && num_le_i64(n, npos) {
                            break;
                        }
                    }
                    let kind = match &*key.k() {
                        Kind::Str(s) if is_ident(s) => FieldKind::Named,
                        _ => FieldKind::Expr,
                    };
                    push_field(&tbl, kind, Some(key.clone()), v.clone());
                    keys_set.insert(kv.clone());
                }
                if let Some(l) = layout.as_mut() {
                    l.insert(kv);
                }
                stats.remove(j);
                changed = true;
                continue;
            }
            let mut setlist = false;
            if let Kind::SetListMulti { table, index, expr } = &*s2.k() {
                let table_is_t =
                    matches!(&*table.k(), Kind::Name { var: Some(v), .. } if same_var(v, &t));
                if table_is_t {
                    if let Some(idx) = key_number(index) {
                        if num_eq_i64(idx, npos + 1)
                            && !multi_done
                            && !_refs_var(expr, &t)
                            && !keys_numeric(&keys_set)
                        {
                            push_field(&tbl, FieldKind::Pos, None, expr.clone());
                            multi_done = true;
                            stats.remove(j);
                            changed = true;
                            setlist = true;
                        }
                    }
                }
            }
            if setlist {
                continue;
            }
            let reads = _ctor_reads(&tbl, captured);
            let mut k = j;
            if let Some(reads) = &reads {
                while k < stats.len()
                    && k < j + 64
                    && !_is_field_store(&stats[k], &t)
                    && !_refs_var(&stats[k], &t)
                    && !_closure_captures(&stats[k], closure_captures, &t)
                    && !matches!(&*stats[k].k(), Kind::Close { .. })
                    && !stat_defs(&stats[k])
                        .iter()
                        .any(|v| reads.contains(&var_id(v)))
                {
                    k += 1;
                }
            }
            if reads.is_some() && k > j && k < stats.len() && _is_field_store(&stats[k], &t) {
                let ctor = stats.remove(i);
                stats.insert(k - 1, ctor);
                i = k - 1;
                j = i + 1;
                continue;
            }
            break;
        }
        i += 1;
    }
    changed
}

pub fn fold_table_ctors(f: &FuncRef) -> bool {
    let caps = Captures::from_func(f);
    fold_table_ctors_with(f, &caps)
}

pub fn fold_table_ctors_with(f: &FuncRef, caps: &Captures) -> bool {
    let cfg = match &f.borrow().cfg {
        Some(c) => c.clone(),
        None => return false,
    };
    let mut changed = false;
    for b in cfg.blocks() {
        let mut stats = {
            let mut bd = b.borrow_mut();
            std::mem::take(&mut bd.stats)
        };
        if fold_block(&mut stats, &caps.captured, &caps.closure_captures) {
            changed = true;
        }
        b.borrow_mut().stats = stats;
    }
    changed
}

// LeakD - made by prostone
