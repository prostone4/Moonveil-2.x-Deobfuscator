// Coded by prostone

use crate::vm::value::Value;

pub enum MvError {
    Syntax(String),
    Loader(String),
    Constant(String),
    Runtime(String),
    Cff(String),
    CffIr(String),
    Lift(String),
    Decomp(String),
    ScopeErr(String),
    Struct(String),
    Fox(String),
    Native(String),
    Lower(String),
    Unsupported(String),
    VmwIpe,
    NotConst,
    Lua(Value),
    ErrorCall(Value),
    PathEnd(String),
    BreakEx,
    ContinueEx,
    ReturnEx(Vec<Value>),
    EnvKeyed(String),
    KeyNeeded(Vec<i64>),
    Rejected(String),
    Msg(String),
}

pub type Res<T> = Result<T, MvError>;

impl std::fmt::Display for MvError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            MvError::Syntax(s)
            | MvError::Loader(s)
            | MvError::Constant(s)
            | MvError::Runtime(s)
            | MvError::Cff(s)
            | MvError::CffIr(s)
            | MvError::Lift(s)
            | MvError::Decomp(s)
            | MvError::ScopeErr(s)
            | MvError::Struct(s)
            | MvError::Fox(s)
            | MvError::Native(s)
            | MvError::Lower(s)
            | MvError::Unsupported(s)
            | MvError::PathEnd(s)
            | MvError::EnvKeyed(s)
            | MvError::Rejected(s)
            | MvError::Msg(s) => f.write_str(s),
            MvError::NotConst => f.write_str("not a constant"),
            MvError::VmwIpe => f.write_str("VM runtime wiped"),
            MvError::Lua(v) | MvError::ErrorCall(v) => {
                write!(f, "lua error: {}", crate::vm::value::display(v))
            }
            MvError::BreakEx => f.write_str("break"),
            MvError::ContinueEx => f.write_str("continue"),
            MvError::ReturnEx(vals) => write!(f, "return {} value(s)", vals.len()),
            MvError::KeyNeeded(regs) => {
                write!(f, "encrypted prototype: key in registers ({})", regs.len())
            }
        }
    }
}

impl std::fmt::Debug for MvError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(self, f)
    }
}

impl std::error::Error for MvError {}

impl From<crate::syntax::parser::LuaSyntaxError> for MvError {
    fn from(e: crate::syntax::parser::LuaSyntaxError) -> MvError {
        MvError::Syntax(e.0)
    }
}

// Made by LeakD
