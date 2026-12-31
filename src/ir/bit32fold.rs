// LeakD deobfuscator - leakd.fr

use crate::common::py::Int128;
use crate::common::py::Num;

pub const MASK: i128 = 0xFFFF_FFFF;

const M32: u32 = 0xFFFF_FFFF;

fn _u32(x: &Num) -> Option<i128> {
    match *x {
        Num::Int(v) => Some((v & MASK).to_i128()),
        Num::Float(f) => {
            if f.is_nan() || f.fract() != 0.0 || f.abs() >= 9007199254740992.0 {
                return None;
            }
            Some((f as i128) & MASK)
        }
    }
}

fn _int(x: &Num) -> Option<i128> {
    match *x {
        Num::Int(v) => Some((v).to_i128()),
        Num::Float(f) => {
            if f.is_nan() || f.fract() != 0.0 || f.abs() >= 9007199254740992.0 {
                return None;
            }
            Some(f as i128)
        }
    }
}

fn _shift(r: u32, i: i128) -> u32 {
    if i < 0 {
        let n = i.unsigned_abs();
        if n >= 32 {
            0
        } else {
            r >> (n as u32)
        }
    } else {
        let n = i as u128;
        if n >= 32 {
            0
        } else {
            (r << (n as u32)) & M32
        }
    }
}

fn _shift_neg(r: u32, i: i128) -> u32 {
    if i < 0 {
        let n = i.unsigned_abs();
        if n >= 32 {
            0
        } else {
            (r << (n as u32)) & M32
        }
    } else {
        let n = i as u128;
        if n >= 32 {
            0
        } else {
            r >> (n as u32)
        }
    }
}

pub fn bit32_eval(name: &str, args: &[Num]) -> Option<Num> {
    if name == "band" || name == "bor" || name == "bxor" {
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(_u32(a)?);
        }
        let mut r = if name == "band" { MASK } else { 0 };
        for v in vals {
            r = if name == "band" {
                r & v
            } else if name == "bor" {
                r | v
            } else {
                r ^ v
            };
        }
        return Some(Num::Int(Int128::from_i128(r)));
    }
    if name == "bnot" {
        let r = _u32(args.first()?)?;
        return Some(Num::Int(Int128::from_i128((!r) & MASK)));
    }
    if name == "lshift"
        || name == "rshift"
        || name == "arshift"
        || name == "lrotate"
        || name == "rrotate"
    {
        if args.len() < 2 {
            return None;
        }
        let r = _u32(&args[0])? as u32;
        let i = _int(&args[1])?;
        if name == "lshift" {
            return Some(Num::Int(Int128::from_i128(_shift(r, i) as i128)));
        }
        if name == "rshift" {
            return Some(Num::Int(Int128::from_i128(_shift_neg(r, i) as i128)));
        }
        if name == "arshift" {
            if i < 0 || (r & 0x8000_0000) == 0 {
                return Some(Num::Int(Int128::from_i128(_shift_neg(r, i) as i128)));
            }
            if i >= 32 {
                return Some(Num::Int(Int128::from_i128(MASK)));
            }
            let i = i as u32;
            return Some(Num::Int(Int128::from_i128(
                ((r >> i) | (!(M32 >> i) & M32)) as i128,
            )));
        }
        let mut i = i;
        if name == "rrotate" {
            i = i.wrapping_neg();
        }
        i &= 31;
        let i = i as u32;
        if i == 0 {
            return Some(Num::Int(Int128::from_i128(r as i128)));
        }
        return Some(Num::Int(Int128::from_i128(
            ((r.wrapping_shl(i) | (r >> (32 - i))) & M32) as i128,
        )));
    }
    if name == "extract" || name == "replace" {
        let n = args.len();
        if name == "extract" && (n == 2 || n == 3) {
            let r = _u32(&args[0])?;
            let f = _int(&args[1])?;
            let w = if n == 3 { _int(&args[2])? } else { 1 };
            if f < 0 || w <= 0 || f > 32 - w {
                return None;
            }
            return Some(Num::Int(Int128::from_i128((r >> f) & ((1i128 << w) - 1))));
        }
        if name == "replace" && (n == 3 || n == 4) {
            let r = _u32(&args[0])?;
            let v = _u32(&args[1])?;
            let f = _int(&args[2])?;
            let w = if n == 4 { _int(&args[3])? } else { 1 };
            if f < 0 || w <= 0 || f > 32 - w {
                return None;
            }
            let m = (1i128 << w) - 1;
            return Some(Num::Int(Int128::from_i128(
                (r & !(m << f) & MASK) | ((v & m) << f),
            )));
        }
        return None;
    }
    if name == "countlz" || name == "countrz" || name == "byteswap" {
        let r = _u32(args.first()?)? as u32;
        if name == "countlz" {
            return Some(Num::Int(Int128::from_i128(r.leading_zeros() as i128)));
        }
        if name == "countrz" {
            return Some(Num::Int(if r == 0 {
                Int128::from_i128(32)
            } else {
                Int128::from_i128(r.trailing_zeros() as i128)
            }));
        }
        return Some(Num::Int(Int128::from_i128(r.swap_bytes() as i128)));
    }
    None
}

// LeakD | leakd.fr
