// LeakD | leakd.fr

use std::fmt::Write as _;

pub type PyStr = std::rc::Rc<str>;

pub fn is_digit_char(c: char) -> bool {
    if c.is_ascii_digit() {
        return true;
    }
    match c as u32 {
        0x00B2 | 0x00B3 | 0x00B9 => true,
        0x0660..=0x0669
        | 0x06F0..=0x06F9
        | 0x07C0..=0x07C9
        | 0x0966..=0x096F
        | 0x09E6..=0x09EF
        | 0x0A66..=0x0A6F
        | 0x0AE6..=0x0AEF
        | 0x0B66..=0x0B6F
        | 0x0BE6..=0x0BEF
        | 0x0C66..=0x0C6F
        | 0x0CE6..=0x0CEF
        | 0x0D66..=0x0D6F
        | 0x0DE6..=0x0DEF
        | 0x0E50..=0x0E59
        | 0x0ED0..=0x0ED9
        | 0x0F20..=0x0F29
        | 0x1040..=0x1049
        | 0x1090..=0x1099
        | 0x17E0..=0x17E9
        | 0x1810..=0x1819
        | 0x1946..=0x194F
        | 0x19D0..=0x19D9
        | 0x1A80..=0x1A89
        | 0x1A90..=0x1A99
        | 0x1B50..=0x1B59
        | 0x1BB0..=0x1BB9
        | 0x1C40..=0x1C49
        | 0x1C50..=0x1C59
        | 0xA620..=0xA629
        | 0xA8D0..=0xA8D9
        | 0xA900..=0xA909
        | 0xA9D0..=0xA9D9
        | 0xA9F0..=0xA9F9
        | 0xAA50..=0xAA59
        | 0xABF0..=0xABF9
        | 0xFF10..=0xFF19
        | 0x104A0..=0x104A9
        | 0x11066..=0x1106F
        | 0x110F0..=0x110F9
        | 0x11136..=0x1113F
        | 0x111D0..=0x111D9
        | 0x112F0..=0x112F9
        | 0x11450..=0x11459
        | 0x114D0..=0x114D9
        | 0x11650..=0x11659
        | 0x116C0..=0x116C9
        | 0x11730..=0x11739
        | 0x118E0..=0x118E9
        | 0x11950..=0x11959
        | 0x11C50..=0x11C59
        | 0x11D50..=0x11D59
        | 0x11DA0..=0x11DA9
        | 0x16A60..=0x16A69
        | 0x16AC0..=0x16AC9
        | 0x16B50..=0x16B59
        | 0x1D7CE..=0x1D7FF
        | 0x1E140..=0x1E149
        | 0x1E2F0..=0x1E2F9
        | 0x1E950..=0x1E959
        | 0x1FBF0..=0x1FBF9 => true,
        _ => false,
    }
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Int128 {
    pub lo: u64,
    pub hi: u64,
}

impl Int128 {
    pub const ZERO: Int128 = Int128 { lo: 0, hi: 0 };
    pub const ONE: Int128 = Int128 { lo: 1, hi: 0 };

    #[inline]
    pub const fn from_i128(v: i128) -> Int128 {
        Int128 {
            lo: v as u128 as u64,
            hi: ((v as u128) >> 64) as u64,
        }
    }

    #[inline]
    pub const fn to_i128(self) -> i128 {
        ((self.hi as u128) << 64 | self.lo as u128) as i128
    }

    #[inline]
    pub fn to_i64(self) -> i64 {
        self.to_i128() as i64
    }

    #[inline]
    pub fn to_u64(self) -> u64 {
        self.to_i128() as u64
    }

    #[inline]
    pub fn to_usize(self) -> usize {
        self.to_i128() as usize
    }

    #[inline]
    pub fn to_u32(self) -> u32 {
        self.to_i128() as u32
    }

    #[inline]
    pub fn to_f64(self) -> f64 {
        self.to_i128() as f64
    }

    #[inline]
    pub fn is_zero(self) -> bool {
        self.lo == 0 && self.hi == 0
    }

    #[inline]
    pub fn is_negative(self) -> bool {
        (self.hi as i64) < 0
    }

    #[inline]
    pub fn abs(self) -> Int128 {
        Int128::from_i128(self.to_i128().abs())
    }

    #[inline]
    pub fn unsigned_abs(self) -> u128 {
        self.to_i128().unsigned_abs()
    }

    #[inline]
    pub fn saturating_abs(self) -> Int128 {
        Int128::from_i128(self.to_i128().saturating_abs())
    }

    #[inline]
    pub fn signum(self) -> Int128 {
        Int128::from_i128(self.to_i128().signum())
    }

    #[inline]
    pub fn count_ones(self) -> u32 {
        self.lo.count_ones() + self.hi.count_ones()
    }

    #[inline]
    pub fn leading_zeros(self) -> u32 {
        if self.hi != 0 {
            self.hi.leading_zeros()
        } else {
            64 + self.lo.leading_zeros()
        }
    }

    #[inline]
    pub fn trailing_zeros(self) -> u32 {
        if self.lo != 0 {
            self.lo.trailing_zeros()
        } else {
            64 + self.hi.trailing_zeros()
        }
    }

    #[inline]
    pub fn pow(self, exp: u32) -> Int128 {
        Int128::from_i128(self.to_i128().pow(exp))
    }

    #[inline]
    pub fn rem_euclid(self, rhs: Int128) -> Int128 {
        Int128::from_i128(self.to_i128().rem_euclid(rhs.to_i128()))
    }

    #[inline]
    pub fn checked_add(self, rhs: Int128) -> Option<Int128> {
        self.to_i128()
            .checked_add(rhs.to_i128())
            .map(Int128::from_i128)
    }

    #[inline]
    pub fn checked_sub(self, rhs: Int128) -> Option<Int128> {
        self.to_i128()
            .checked_sub(rhs.to_i128())
            .map(Int128::from_i128)
    }

    #[inline]
    pub fn checked_mul(self, rhs: Int128) -> Option<Int128> {
        self.to_i128()
            .checked_mul(rhs.to_i128())
            .map(Int128::from_i128)
    }

    #[inline]
    pub fn checked_rem(self, rhs: Int128) -> Option<Int128> {
        self.to_i128()
            .checked_rem(rhs.to_i128())
            .map(Int128::from_i128)
    }

    #[inline]
    pub fn checked_pow(self, exp: u32) -> Option<Int128> {
        self.to_i128().checked_pow(exp).map(Int128::from_i128)
    }

    #[inline]
    pub fn saturating_add(self, rhs: Int128) -> Int128 {
        Int128::from_i128(self.to_i128().saturating_add(rhs.to_i128()))
    }

    #[inline]
    pub fn saturating_sub(self, rhs: Int128) -> Int128 {
        Int128::from_i128(self.to_i128().saturating_sub(rhs.to_i128()))
    }

    #[inline]
    pub fn wrapping_add(self, rhs: Int128) -> Int128 {
        Int128::from_i128(self.to_i128().wrapping_add(rhs.to_i128()))
    }

    #[inline]
    pub fn wrapping_sub(self, rhs: Int128) -> Int128 {
        Int128::from_i128(self.to_i128().wrapping_sub(rhs.to_i128()))
    }

    #[inline]
    pub fn wrapping_mul(self, rhs: Int128) -> Int128 {
        Int128::from_i128(self.to_i128().wrapping_mul(rhs.to_i128()))
    }
}

macro_rules! int128_from {
    ($($t:ty),* $(,)?) => {$(
        impl From<$t> for Int128 {
            #[inline]
            fn from(v: $t) -> Int128 {
                Int128::from_i128(v as i128)
            }
        }
    )*};
}

int128_from!(i128, i64, i32, i16, i8, u64, u32, u16, u8, usize, isize, bool);

impl From<Int128> for i128 {
    #[inline]
    fn from(v: Int128) -> i128 {
        v.to_i128()
    }
}

macro_rules! int128_try_from {
    ($($t:ty),* $(,)?) => {$(
        impl TryFrom<Int128> for $t {
            type Error = std::num::TryFromIntError;
            #[inline]
            fn try_from(v: Int128) -> Result<$t, Self::Error> {
                <$t>::try_from(v.to_i128())
            }
        }
    )*};
}

int128_try_from!(i64, i32, i16, i8, u64, u32, u16, u8, usize, isize, u128);

macro_rules! int128_binops {
    ($($tr:ident::$meth:ident),* $(,)?) => {$(
        impl std::ops::$tr for Int128 {
            type Output = Int128;
            #[inline]
            fn $meth(self, rhs: Int128) -> Int128 {
                Int128::from_i128(std::ops::$tr::$meth(self.to_i128(), rhs.to_i128()))
            }
        }
        impl std::ops::$tr<i128> for Int128 {
            type Output = Int128;
            #[inline]
            fn $meth(self, rhs: i128) -> Int128 {
                Int128::from_i128(std::ops::$tr::$meth(self.to_i128(), rhs))
            }
        }
        impl std::ops::$tr<Int128> for i128 {
            type Output = Int128;
            #[inline]
            fn $meth(self, rhs: Int128) -> Int128 {
                Int128::from_i128(std::ops::$tr::$meth(self, rhs.to_i128()))
            }
        }
    )*};
}

int128_binops!(
    Add::add,
    Sub::sub,
    Mul::mul,
    Div::div,
    Rem::rem,
    BitAnd::bitand,
    BitOr::bitor,
    BitXor::bitxor,
);

impl std::ops::Neg for Int128 {
    type Output = Int128;
    #[inline]
    fn neg(self) -> Int128 {
        Int128::from_i128(-self.to_i128())
    }
}

impl std::ops::Not for Int128 {
    type Output = Int128;
    #[inline]
    fn not(self) -> Int128 {
        Int128::from_i128(!self.to_i128())
    }
}

macro_rules! int128_shifts {
    ($($tr:ident::$meth:ident),* $(,)?) => {$(
        impl std::ops::$tr<u32> for Int128 {
            type Output = Int128;
            #[inline]
            fn $meth(self, rhs: u32) -> Int128 {
                Int128::from_i128(std::ops::$tr::$meth(self.to_i128(), rhs))
            }
        }
        impl std::ops::$tr<usize> for Int128 {
            type Output = Int128;
            #[inline]
            fn $meth(self, rhs: usize) -> Int128 {
                Int128::from_i128(std::ops::$tr::$meth(self.to_i128(), rhs))
            }
        }
        impl std::ops::$tr<i128> for Int128 {
            type Output = Int128;
            #[inline]
            fn $meth(self, rhs: i128) -> Int128 {
                Int128::from_i128(std::ops::$tr::$meth(self.to_i128(), rhs))
            }
        }
        impl std::ops::$tr<Int128> for Int128 {
            type Output = Int128;
            #[inline]
            fn $meth(self, rhs: Int128) -> Int128 {
                Int128::from_i128(std::ops::$tr::$meth(self.to_i128(), rhs.to_i128()))
            }
        }
    )*};
}

int128_shifts!(Shl::shl, Shr::shr);

impl PartialEq for Int128 {
    #[inline]
    fn eq(&self, other: &Int128) -> bool {
        self.lo == other.lo && self.hi == other.hi
    }
}

impl Eq for Int128 {}

impl Ord for Int128 {
    #[inline]
    fn cmp(&self, other: &Int128) -> std::cmp::Ordering {
        self.to_i128().cmp(&other.to_i128())
    }
}

impl PartialOrd for Int128 {
    #[inline]
    fn partial_cmp(&self, other: &Int128) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq<i128> for Int128 {
    #[inline]
    fn eq(&self, other: &i128) -> bool {
        self.to_i128() == *other
    }
}

impl PartialEq<Int128> for i128 {
    #[inline]
    fn eq(&self, other: &Int128) -> bool {
        *self == other.to_i128()
    }
}

// LeakD - made by prostone

impl PartialOrd<i128> for Int128 {
    #[inline]
    fn partial_cmp(&self, other: &i128) -> Option<std::cmp::Ordering> {
        self.to_i128().partial_cmp(other)
    }
}

impl PartialOrd<Int128> for i128 {
    #[inline]
    fn partial_cmp(&self, other: &Int128) -> Option<std::cmp::Ordering> {
        self.partial_cmp(&other.to_i128())
    }
}

impl std::hash::Hash for Int128 {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.to_i128().hash(state);
    }
}

impl std::fmt::Display for Int128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&self.to_i128(), f)
    }
}

impl std::fmt::Debug for Int128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&self.to_i128(), f)
    }
}

impl std::fmt::LowerHex for Int128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::LowerHex::fmt(&self.to_i128(), f)
    }
}

impl std::fmt::UpperHex for Int128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::UpperHex::fmt(&self.to_i128(), f)
    }
}

impl std::fmt::Octal for Int128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Octal::fmt(&self.to_i128(), f)
    }
}

impl std::fmt::Binary for Int128 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Binary::fmt(&self.to_i128(), f)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Num {
    Int(Int128),
    Float(f64),
}

impl Num {
    pub fn as_f64(&self) -> f64 {
        match *self {
            Num::Int(i) => i.to_f64(),
            Num::Float(f) => f,
        }
    }

    pub fn is_zero(&self) -> bool {
        match *self {
            Num::Int(i) => i.is_zero(),
            Num::Float(f) => f == 0.0,
        }
    }

    pub fn negate(&self) -> Num {
        match *self {
            Num::Int(i) => Num::Int(-i),
            Num::Float(f) => Num::Float(-f),
        }
    }
}

pub fn py_repr_float(v: f64) -> String {
    if v.is_nan() {
        return "nan".to_string();
    }
    if v.is_infinite() {
        return if v > 0.0 {
            "inf".to_string()
        } else {
            "-inf".to_string()
        };
    }
    if v == 0.0 {
        return if v.is_sign_negative() {
            "-0.0".to_string()
        } else {
            "0.0".to_string()
        };
    }
    let neg = v < 0.0;
    let a = v.abs();
    let (digits, exp) = shortest_digits(a);
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    if exp < -4 || exp >= 16 {
        out.push_str(&digits[0..1]);
        if digits.len() > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        out.push(if exp < 0 { '-' } else { '+' });
        let e = exp.abs();
        let _ = write!(out, "{:02}", e);
    } else if exp < 0 {
        out.push_str("0.");
        for _ in 0..(-exp - 1) {
            out.push('0');
        }
        out.push_str(&digits);
    } else {
        let int_len = (exp + 1) as usize;
        if digits.len() <= int_len {
            out.push_str(&digits);
            for _ in 0..(int_len - digits.len()) {
                out.push('0');
            }
            out.push_str(".0");
        } else {
            out.push_str(&digits[..int_len]);
            out.push('.');
            out.push_str(&digits[int_len..]);
        }
    }
    out
}

fn shortest_digits(a: f64) -> (String, i32) {
    for n in 1..=17usize {
        let s = format!("{:.*e}", n - 1, a);
        if s.parse::<f64>().ok() == Some(a) {
            let (mant, exp) = s.split_once('e').unwrap();
            let exp: i32 = exp.parse().unwrap();
            let digits: String = mant.chars().filter(|c| *c != '.').collect();
            return (digits, exp);
        }
    }
    let s = format!("{:.16e}", a);
    let (mant, exp) = s.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    (mant.chars().filter(|c| *c != '.').collect(), exp)
}

pub fn py_format_g17(v: f64) -> String {
    if v.is_nan() {
        return "nan".to_string();
    }
    if v.is_infinite() {
        return if v > 0.0 {
            "inf".to_string()
        } else {
            "-inf".to_string()
        };
    }
    if v == 0.0 {
        return if v.is_sign_negative() {
            "-0".to_string()
        } else {
            "0".to_string()
        };
    }
    let neg = v < 0.0;
    let a = v.abs();
    let sci = format!("{:.*e}", 16, a);
    let (mant, exp) = sci.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let mut digits: String = mant.chars().filter(|c| *c != '.').collect();
    while digits.len() > 1 && digits.ends_with('0') {
        digits.pop();
    }
    let mut out = String::new();
    if neg {
        out.push('-');
    }
    if exp < -4 || exp >= 17 {
        out.push_str(&digits[0..1]);
        if digits.len() > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        out.push(if exp < 0 { '-' } else { '+' });
        let e = exp.abs();
        let _ = write!(out, "{:02}", e);
    } else if exp < 0 {
        out.push_str("0.");
        for _ in 0..(-exp - 1) {
            out.push('0');
        }
        out.push_str(&digits);
    } else {
        let int_len = (exp + 1) as usize;
        if digits.len() <= int_len {
            out.push_str(&digits);
            for _ in 0..(int_len - digits.len()) {
                out.push('0');
            }
        } else {
            out.push_str(&digits[..int_len]);
            out.push('.');
            out.push_str(&digits[int_len..]);
        }
    }
    out
}

impl Num {
    pub fn py_repr(&self) -> String {
        match *self {
            Num::Int(i) => i.to_string(),
            Num::Float(f) => py_repr_float(f),
        }
    }
}

pub fn format_number(v: &Num) -> String {
    match *v {
        Num::Int(i) => i.to_string(),
        Num::Float(f) => {
            if f.is_nan() {
                return "(0/0)".to_string();
            }
            if f == f64::INFINITY {
                return "math.huge".to_string();
            }
            if f == f64::NEG_INFINITY {
                return "-math.huge".to_string();
            }
            if f.fract() == 0.0 && f.abs() < 9.223372036854776e18 {
                if f == 0.0 && f.is_sign_negative() {
                    return "-0".to_string();
                }
                let i = f as i128;
                return i.to_string();
            }
            let r = py_repr_float(f);
            if r.contains('e') || r.contains('E') {
                let g = py_format_g17(f);
                if g.parse::<f64>().ok() != Some(f) {
                    return r;
                }
                return g;
            }
            r
        }
    }
}

pub fn parse_number(text: &[u8]) -> Num {
    let t: String = text.iter().map(|&b| b as char).collect();
    let t = t.replace('_', "");
    let tl = t.to_ascii_lowercase();
    if let Some(rest) = tl.strip_prefix("0b") {
        if let Ok(v) = i128::from_str_radix(rest, 2) {
            return Num::Int(Int128::from_i128(v));
        }
    }
    if let Some(rest) = tl.strip_prefix("0x") {
        if tl.contains('.') || tl.contains('p') {
            if let Ok(f) = parse_hex_float(&tl) {
                return Num::Float(f);
            }
        } else if let Ok(v) = i128::from_str_radix(rest, 16) {
            return Num::Int(Int128::from_i128(v));
        }
    }
    if tl.contains('.') || tl.contains('e') {
        if let Ok(f) = tl.parse::<f64>() {
            return Num::Float(f);
        }
    }
    if let Ok(v) = tl.parse::<i128>() {
        return Num::Int(Int128::from_i128(v));
    }
    Num::Float(tl.parse::<f64>().unwrap_or(0.0))
}

pub fn parse_hex_float(t: &str) -> Result<f64, ()> {
    let body = t.strip_prefix("0x").unwrap_or(t);
    let (mant, exp) = match body.split_once('p') {
        Some((m, e)) => (m, e.parse::<i32>().map_err(|_| ())?),
        None => (body, 0),
    };
    let (int_part, frac_part) = match mant.split_once('.') {
        Some((i, f)) => (i, f),
        None => (mant, ""),
    };
    let mut v = 0.0f64;
    for c in int_part.chars() {
        v = v * 16.0 + c.to_digit(16).ok_or(())? as f64;
    }
    let mut scale = 1.0 / 16.0;
    for c in frac_part.chars() {
        v += c.to_digit(16).ok_or(())? as f64 * scale;
        scale /= 16.0;
    }
    Ok(v * 2f64.powi(exp))
}

pub fn decode_utf8(raw: &[u8]) -> Option<Vec<char>> {
    std::str::from_utf8(raw).ok().map(|s| s.chars().collect())
}

pub fn latin1_to_string(raw: &[u8]) -> String {
    raw.iter().map(|&b| b as char).collect()
}

pub fn string_to_latin1(s: &str) -> Option<Vec<u8>> {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0usize;
    while i < b.len() {
        let x = b[i];
        if x < 0x80 {
            out.push(x);
            i += 1;
        } else if x == 0xC2 || x == 0xC3 {
            if i + 1 >= b.len() {
                return None;
            }
            let y = b[i + 1];
            out.push(((x & 0x1F) << 6) | (y & 0x3F));
            i += 2;
        } else {
            return None;
        }
    }
    Some(out)
}

pub fn char_byte(s: &str, i: usize) -> Option<u8> {
    s.chars().nth(i).map(|c| c as u32 as u8)
}

pub fn char_len(s: &str) -> usize {
    s.chars().count()
}

pub fn char_slice(s: &str, i: usize, j: usize) -> String {
    s.chars().skip(i).take(j.saturating_sub(i)).collect()
}

use std::collections::HashMap;
use std::hash::{BuildHasher, Hasher};

const FX_K: u64 = 0x51_7c_c1_b7_27_22_0a_95;

#[derive(Default, Clone)]
pub struct FxHasher {
    hash: u64,
}

impl FxHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(FX_K);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut b = bytes;
        while b.len() >= 8 {
            let mut w = [0u8; 8];
            w.copy_from_slice(&b[..8]);
            self.add(u64::from_le_bytes(w));
            b = &b[8..];
        }
        if !b.is_empty() {
            let mut w = [0u8; 8];
            w[..b.len()].copy_from_slice(b);
            self.add(u64::from_le_bytes(w));
        }
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add(i as u64);
    }
    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add(i as u64);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add(i as u64);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add(i);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add(i as u64);
    }
    #[inline]
    fn write_i64(&mut self, i: i64) {
        self.add(i as u64);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

#[derive(Default, Clone)]
pub struct FxBuildHasher;

impl BuildHasher for FxBuildHasher {
    type Hasher = FxHasher;
    #[inline]
    fn build_hasher(&self) -> FxHasher {
        FxHasher::default()
    }
}

pub type FxHashMap<K, V> = HashMap<K, V, FxBuildHasher>;

// leakd.fr
