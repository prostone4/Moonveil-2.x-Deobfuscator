// prostone - leakd.fr

use std::collections::HashMap;
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::OnceLock;
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::common::py;

pub const DEFAULT_TIMEOUT: Duration = Duration::from_secs(600);

pub trait IntoTimeout {
    fn into_duration(self) -> Duration;
}

impl IntoTimeout for Duration {
    fn into_duration(self) -> Duration {
        self
    }
}

impl IntoTimeout for &Duration {
    fn into_duration(self) -> Duration {
        *self
    }
}

macro_rules! impl_timeout_unsigned {
    ($($t:ty),* $(,)?) => {
        $(
            impl IntoTimeout for $t {
                fn into_duration(self) -> Duration {
                    Duration::from_secs(self as u64)
                }
            }
        )*
    };
}

impl_timeout_unsigned!(u8, u16, u32, u64, usize);

macro_rules! impl_timeout_signed {
    ($($t:ty),* $(,)?) => {
        $(
            impl IntoTimeout for $t {
                fn into_duration(self) -> Duration {
                    Duration::from_secs(self.max(0) as u64)
                }
            }
        )*
    };
}

impl_timeout_signed!(i8, i16, i32, i64, isize);

impl IntoTimeout for f32 {
    fn into_duration(self) -> Duration {
        (self as f64).into_duration()
    }
}

impl IntoTimeout for f64 {
    fn into_duration(self) -> Duration {
        if !(self > 0.0) {
            Duration::ZERO
        } else {
            Duration::try_from_secs_f64(self).unwrap_or(Duration::MAX)
        }
    }
}

#[allow(non_camel_case_types)]
#[derive(Clone, Debug)]
pub enum RuntimeError_ {
    LuauNotFound { helpers: bool },
    Failed { code: i32, err: String, out: String },
    Timeout { secs: f64 },
    CoprocTimeout,
    CoprocEnded,
    VmCaptureFailed(String),
    HelperError(String),
    UnknownSharedString(i64),
    ProtocolError(String),
    Io(String),
    TypeError(String),
}

impl fmt::Display for RuntimeError_ {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RuntimeError_::LuauNotFound { helpers: true } => write!(
                f,
                "luau executable not found in PATH (required to evaluate MoonVeil helpers)"
            ),
            RuntimeError_::LuauNotFound { helpers: false } => {
                write!(f, "luau executable not found in PATH")
            }
            RuntimeError_::Failed { code, err, out } => {
                write!(f, "luau failed ({}): {}\n{}", code, err, out)
            }
            RuntimeError_::Timeout { secs } => {
                write!(f, "luau timed out after {} seconds", secs)
            }
            RuntimeError_::CoprocTimeout => write!(f, "luau co-process timeout"),
            RuntimeError_::CoprocEnded => write!(f, "luau co-process ended"),
            RuntimeError_::VmCaptureFailed(line) => write!(f, "VM capture failed: {}", line),
            RuntimeError_::HelperError(msg) => write!(f, "helper error: {}", msg),
            RuntimeError_::UnknownSharedString(k) => {
                write!(f, "luau co-process: unknown shared string {}", k)
            }
            RuntimeError_::ProtocolError(msg) => write!(f, "{}", msg),
            RuntimeError_::Io(msg) => write!(f, "{}", msg),
            RuntimeError_::TypeError(msg) => write!(f, "{}", msg),
        }
    }
}

impl std::error::Error for RuntimeError_ {}

fn io_err(e: std::io::Error) -> RuntimeError_ {
    RuntimeError_::Io(e.to_string())
}

static LUAU: OnceLock<Option<PathBuf>> = OnceLock::new();

pub fn luau_path() -> Option<&'static Path> {
    LUAU.get_or_init(|| which("luau").or_else(|| which("luau.exe")))
        .as_deref()
}

fn is_executable_file(p: &Path) -> bool {
    fs::metadata(p).map(|m| m.is_file()).unwrap_or(false)
}

fn which(name: &str) -> Option<PathBuf> {
    if name.contains('/') || name.contains('\\') {
        let p = PathBuf::from(name);
        return if is_executable_file(&p) {
            Some(p)
        } else {
            None
        };
    }
    let path = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path) {
        let dir = if dir.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            dir
        };
        let cand = dir.join(name);
        if is_executable_file(&cand) {
            return Some(cand);
        }
    }
    None
}

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempFile {
    path: PathBuf,
}

impl TempFile {
    fn path(&self) -> &Path {
        &self.path
    }

    fn into_path(mut self) -> PathBuf {
        std::mem::take(&mut self.path)
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

fn create_temp_file() -> std::io::Result<(PathBuf, File)> {
    let dir = std::env::temp_dir();
    loop {
        let n = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos() as u64)
            .unwrap_or(0);
        let path = dir.join(format!(
            "mvdeobf_{:x}{:x}{:x}.luau",
            std::process::id(),
            nanos,
            n
        ));
        match OpenOptions::new().write(true).create_new(true).open(&path) {
            Ok(f) => return Ok((path, f)),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
}

fn write_temp_luau(code: &str) -> Result<TempFile, RuntimeError_> {
    let (path, mut file) = create_temp_file().map_err(io_err)?;
    let tmp = TempFile { path };
    file.write_all(code.as_bytes())
        .and_then(|_| file.flush())
        .map_err(io_err)?;
    drop(file);
    Ok(tmp)
}

fn read_all(mut r: impl Read) -> Vec<u8> {
    let mut out = Vec::new();
    let _ = r.read_to_end(&mut out);
    out
}

fn tail(s: &str, n: usize) -> String {
    let len = py::char_len(s);
    if len <= n {
        s.to_string()
    } else {
        py::char_slice(s, len - n, len)
    }
}

pub fn run_luau<T: IntoTimeout>(code: &str, timeout: T) -> Result<String, RuntimeError_> {
    let timeout = timeout.into_duration();
    let luau = luau_path().ok_or(RuntimeError_::LuauNotFound { helpers: true })?;
    let tmp = write_temp_luau(code)?;
    let mut child = Command::new(luau)
        .arg(tmp.path())
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(io_err)?;
    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let out_h = thread::spawn(move || read_all(stdout));
    let err_h = thread::spawn(move || read_all(stderr));

    let deadline = Instant::now().checked_add(timeout);
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => {
                if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = out_h.join();
                    let _ = err_h.join();
                    return Err(RuntimeError_::Timeout {
                        secs: timeout.as_secs_f64(),
                    });
                }
                thread::sleep(Duration::from_millis(5));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_h.join();
                let _ = err_h.join();
                return Err(io_err(e));
            }
        }
    };

    let out_raw = out_h.join().unwrap_or_default();
    let err_raw = err_h.join().unwrap_or_default();
    let out = py::latin1_to_string(&out_raw).replace("\r\n", "\n");
    let err = py::latin1_to_string(&err_raw);
    let code_n = status.code().unwrap_or(-1);
    if code_n != 0 {
        return Err(RuntimeError_::Failed {
            code: code_n,
            err: tail(&err, 3000),
            out: tail(&out, 2000),
        });
    }
    Ok(out)
}

pub const SERIALIZE_LUA: &str = r#"
local __hext = {}
for __i = 0, 255 do __hext[string.char(__i)] = string.format("%02x", __i) end
local function __hex(s)
    return (string.gsub(s, ".", __hext))
end
local function __ser(v)
    local t = type(v)
    if t == "string" then return "S" .. __hex(v)
    elseif t == "number" then
        if v ~= v then return "Nnan" end
        if v == math.huge then return "Ninf" end
        if v == -math.huge then return "N-inf" end
        if v == math.floor(v) and math.abs(v) < 2^53 then return "I" .. string.format("%d", v) end
        return "F" .. string.format("%.17g", v)
    elseif t == "boolean" then return v and "Btrue" or "Bfalse"
    elseif t == "nil" then return "L"
    else return "X" .. t end
end
"#;

#[derive(Clone, Debug, PartialEq)]
pub enum SerVal {
    Nil,
    Bool(bool),
    Int(i128),
    Float(f64),
    Str(String),
    Opaque(String),
}

pub fn deser(tok: &str) -> SerVal {
    let mut chars = tok.chars();
    let k = match chars.next() {
        Some(k) => k,
        None => return SerVal::Opaque(String::new()),
    };
    let v = chars.as_str();
    match k {
        'S' => match fromhex(v) {
            Some(bytes) => SerVal::Str(py::latin1_to_string(&bytes)),
            None => SerVal::Opaque(v.to_string()),
        },
        'I' => SerVal::Int(v.parse::<i128>().unwrap_or(0)),
        'F' => SerVal::Float(v.parse::<f64>().unwrap_or(f64::NAN)),
        'N' => SerVal::Float(match v {
            "nan" => f64::NAN,
            "inf" => f64::INFINITY,
            "-inf" => f64::NEG_INFINITY,
            _ => f64::NAN,
        }),
        'B' => SerVal::Bool(v == "true"),
        'L' => SerVal::Nil,
        _ => SerVal::Opaque(v.to_string()),
    }
}

fn fromhex(s: &str) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(s.len() / 2);
    let mut hi: Option<u8> = None;
    for c in s.chars() {
        if c == ' ' || ('\t'..='\r').contains(&c) {
            if hi.is_some() {
                return None;
            }
            continue;
        }
        let d = c.to_digit(16)? as u8;
        match hi.take() {
            Some(h) => out.push((h << 4) | d),
            None => hi = Some(d),
        }
    }
    if hi.is_some() {
        return None;
    }
    Some(out)
}

pub fn lua_literal(v: &SerVal) -> Result<String, RuntimeError_> {
    match v {
        SerVal::Nil => Ok("nil".to_string()),
        SerVal::Bool(true) => Ok("true".to_string()),
        SerVal::Bool(false) => Ok("false".to_string()),
        SerVal::Int(i) => Ok(i.to_string()),
        SerVal::Float(f) => Ok(format_lua_float(*f)),
        SerVal::Str(s) => Ok(fast_quote(s)),
        SerVal::Opaque(t) => Err(RuntimeError_::TypeError(format!(
            "unsupported value of Lua type {:?}",
            t
        ))),
    }
}

fn format_lua_float(v: f64) -> String {
    if v.is_nan() {
        return "(0/0)".to_string();
    }
    if v == f64::INFINITY {
        return "math.huge".to_string();
    }
    if v == f64::NEG_INFINITY {
        return "-math.huge".to_string();
    }
    py::py_repr_float(v)
}

pub fn fast_quote(s: &str) -> String {
    if s.chars().any(|c| (c as u32) > 0xFF) {
        return crate::syntax::ast::quote_string(s);
    }
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        let b = c as u32 as u8;
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            32..=126 => out.push(b as char),
            _ => {
                out.push('\\');
                out.push((b'0' + b / 100) as char);
                out.push((b'0' + (b / 10) % 10) as char);
                out.push((b'0' + b % 10) as char);
            }
        }
    }
    out.push('"');
    out
}

// Made by prostone - leakd.fr

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tag {
    Out,
    Err,
}

struct MemoEntry {
    name: String,
    args: Vec<SerVal>,
    vals: Vec<SerVal>,
    nonscalar: bool,
}

pub struct LuauCoproc {
    p: Child,
    path: PathBuf,
    q: Receiver<(Tag, Option<Vec<u8>>)>,
    sid: HashMap<String, i64>,
    sval: HashMap<i64, SerVal>,
    sbytes: usize,
    snext: i64,
    memo: Vec<MemoEntry>,
}

impl LuauCoproc {
    pub const SHARED_MIN: usize = 2048;
    pub const SHARED_MAX_BYTES: usize = 64 * 1024 * 1024;
    pub const MEMO_MAX: usize = 16;

    pub fn new(code: &str) -> Result<LuauCoproc, RuntimeError_> {
        let luau = luau_path().ok_or(RuntimeError_::LuauNotFound { helpers: false })?;
        let tmp = write_temp_luau(code)?;
        let mut child = Command::new(luau)
            .arg("-i")
            .arg(tmp.path())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(io_err)?;
        let stdout = child.stdout.take().expect("piped stdout");
        let stderr = child.stderr.take().expect("piped stderr");
        let (tx, rx) = mpsc::channel();
        let tx_out = tx.clone();
        let tx_err = tx;

        let out_h = thread::Builder::new()
            .name("luau-coproc-out".to_string())
            .spawn(move || pump(stdout, Tag::Out, tx_out));
        let out_h = match out_h {
            Ok(h) => h,
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(io_err(e));
            }
        };
        match thread::Builder::new()
            .name("luau-coproc-err".to_string())
            .spawn(move || pump(stderr, Tag::Err, tx_err))
        {
            Ok(_) => {}
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_h.join();
                return Err(io_err(e));
            }
        }

        Ok(LuauCoproc {
            p: child,
            path: tmp.into_path(),
            q: rx,
            sid: HashMap::new(),
            sval: HashMap::new(),
            sbytes: 0,
            snext: 0,
            memo: Vec::new(),
        })
    }

    pub fn _line<T: IntoTimeout>(&self, timeout: T) -> Result<(Tag, String), RuntimeError_> {
        let timeout = timeout.into_duration();
        let item = match self.q.recv_timeout(timeout) {
            Ok(item) => item,
            Err(RecvTimeoutError::Timeout) | Err(RecvTimeoutError::Disconnected) => {
                return Err(RuntimeError_::CoprocTimeout)
            }
        };
        let (tag, line) = item;
        match line {
            None => {
                if tag == Tag::Out {
                    Err(RuntimeError_::CoprocEnded)
                } else {
                    Ok((tag, String::new()))
                }
            }
            Some(bytes) => {
                let s = py::latin1_to_string(&bytes);
                Ok((tag, s.trim_end_matches(['\r', '\n']).to_string()))
            }
        }
    }

    pub fn start_lines<T: IntoTimeout>(
        &mut self,
        timeout: T,
    ) -> Result<Vec<String>, RuntimeError_> {
        let timeout = timeout.into_duration();
        let mut out = Vec::new();
        loop {
            let (tag, line) = self._line(timeout)?;
            if tag == Tag::Err {
                continue;
            }
            if line.contains("__MV_READY__") {
                break;
            }
            if line.starts_with("NOCAPTURE") {
                self.close();
                return Err(RuntimeError_::VmCaptureFailed(line));
            }
            out.push(line);
        }
        Ok(out)
    }

    pub fn _share(&mut self, s: &str, i: i64) {
        self.sid.insert(s.to_string(), i);
        self.sval.insert(i, SerVal::Str(s.to_string()));
        self.sbytes += py::char_len(s);
    }

    pub fn call<T: IntoTimeout>(
        &mut self,
        name: &str,
        args: &[SerVal],
        timeout: T,
    ) -> Result<(Vec<SerVal>, bool), RuntimeError_> {
        let timeout = timeout.into_duration();
        let big = args
            .iter()
            .any(|a| matches!(a, SerVal::Str(s) if py::char_len(s) >= Self::SHARED_MIN));
        if big {
            if let Some(memo) = self
                .memo
                .iter()
                .find(|m| m.name == name && args_py_eq(&m.args, args))
            {
                return Ok((memo.vals.clone(), memo.nonscalar));
            }
            let (vals, nonscalar) = self._call(name, args, timeout)?;
            if self.memo.len() >= Self::MEMO_MAX {
                self.memo.remove(0);
            }
            self.memo.push(MemoEntry {
                name: name.to_string(),
                args: args.to_vec(),
                vals: vals.clone(),
                nonscalar,
            });
            return Ok((vals, nonscalar));
        }
        self._call(name, args, timeout)
    }

    pub fn _call<T: IntoTimeout>(
        &mut self,
        name: &str,
        args: &[SerVal],
        timeout: T,
    ) -> Result<(Vec<SerVal>, bool), RuntimeError_> {
        let timeout = timeout.into_duration();
        let mut pre: Vec<String> = Vec::new();
        if self.sbytes > Self::SHARED_MAX_BYTES {
            pre.push("__mvsreset()".to_string());
            self.sid.clear();
            self.sval.clear();
            self.sbytes = 0;
        }
        let mut lits: Vec<String> = Vec::with_capacity(args.len());
        for a in args {
            let shared = match a {
                SerVal::Str(s) if py::char_len(s) >= Self::SHARED_MIN => Some(s),
                _ => None,
            };
            let Some(s) = shared else {
                lits.push(lua_literal(a)?);
                continue;
            };
            let i = match self.sid.get(s) {
                Some(&i) => i,
                None => {
                    self.snext += 1;
                    let i = self.snext;
                    pre.push(format!("__mvsput({}, {})", i, lua_literal(a)?));
                    self._share(s, i);
                    i
                }
            };
            lits.push(format!("__mvs[{}]", i));
        }

        let mut parts = pre;
        let mut call = String::from("__mvcall(");
        call.push_str(&lua_literal(&SerVal::Str(name.to_string()))?);
        for lit in &lits {
            call.push_str(", ");
            call.push_str(lit);
        }
        call.push_str(")\n");
        parts.push(call);
        let cmd = parts.join(" ");
        {
            let stdin = match self.p.stdin.as_mut() {
                Some(stdin) => stdin,
                None => {
                    return Err(RuntimeError_::Io(
                        "luau co-process stdin is closed".to_string(),
                    ))
                }
            };
            stdin.write_all(cmd.as_bytes()).map_err(io_err)?;
            stdin.flush().map_err(io_err)?;
        }

        loop {
            let (tag, line) = self._line(timeout)?;
            if tag != Tag::Out || !line.starts_with("__R\t") {
                continue;
            }
            let fields: Vec<&str> = line.split('\t').collect();
            let parts: &[&str] = if fields.len() >= 2 {
                &fields[1..fields.len() - 1]
            } else {
                &[]
            };
            if let Some(first) = parts.first() {
                if let Some(hex) = first.strip_prefix('E') {
                    let msg = match fromhex(hex) {
                        Some(bytes) => py::latin1_to_string(&bytes),
                        None => hex.to_string(),
                    };
                    return Err(RuntimeError_::HelperError(msg));
                }
            }
            let mut vals: Vec<SerVal> = Vec::with_capacity(parts.len());
            for q in parts {
                if *q == "X" {
                    vals.push(SerVal::Nil);
                } else if let Some(rest) = q.strip_prefix('K') {
                    let (kstr, sep, tok) = match rest.split_once(':') {
                        Some((k, tok)) => (k, true, tok),
                        None => (rest, false, ""),
                    };
                    let k: i64 = kstr.parse().map_err(|_| {
                        RuntimeError_::ProtocolError(format!(
                            "malformed shared string id {:?}",
                            kstr
                        ))
                    })?;
                    let v = if sep {
                        let v = deser(tok);
                        match &v {
                            SerVal::Str(s) => {
                                let s = s.clone();
                                self._share(&s, k);
                            }
                            _ => {
                                return Err(RuntimeError_::TypeError(format!(
                                    "shared value is not a string: {:?}",
                                    v
                                )))
                            }
                        }
                        v
                    } else {
                        match self.sval.get(&k) {
                            Some(v) => v.clone(),
                            None => return Err(RuntimeError_::UnknownSharedString(k)),
                        }
                    };
                    vals.push(v);
                } else {
                    vals.push(deser(q));
                }
            }
            let nonscalar = parts.iter().any(|&q| q == "X");
            return Ok((vals, nonscalar));
        }
    }

    pub fn close(&mut self) {
        self.shutdown();
    }

    fn shutdown(&mut self) {
        let _ = self.p.kill();
        let _ = self.p.wait();
        let _ = fs::remove_file(&self.path);
    }
}

impl Drop for LuauCoproc {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn pump(mut stream: impl Read, tag: Tag, tx: Sender<(Tag, Option<Vec<u8>>)>) {
    let mut tail: Vec<u8> = Vec::new();
    let mut buf = vec![0u8; 65536];
    loop {
        let n = match stream.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => n,
            Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        };
        tail.extend_from_slice(&buf[..n]);
        if tail.contains(&b'\r') {
            tail.retain(|&b| b != b'\r');
        }
        loop {
            let nl = match tail.iter().position(|&b| b == b'\n') {
                Some(nl) => nl,
                None => break,
            };
            let mut line: Vec<u8> = tail.drain(..=nl).collect();
            line.pop();
            if line.starts_with(b"> ") {
                line.drain(..2);
            }
            if tx.send((tag, Some(line))).is_err() {
                return;
            }
        }
    }
    if !tail.is_empty() {
        let _ = tx.send((tag, Some(tail)));
    }
    let _ = tx.send((tag, None));
}

fn args_py_eq(a: &[SerVal], b: &[SerVal]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| value_py_eq(x, y))
}

fn value_py_eq(a: &SerVal, b: &SerVal) -> bool {
    match (a, b) {
        (SerVal::Nil, SerVal::Nil) => true,
        (SerVal::Bool(x), SerVal::Bool(y)) => x == y,
        (SerVal::Int(x), SerVal::Int(y)) => x == y,
        (SerVal::Float(x), SerVal::Float(y)) => x == y,
        (SerVal::Str(x), SerVal::Str(y)) => x == y,
        (SerVal::Opaque(x), SerVal::Opaque(y)) => x == y,
        (SerVal::Int(x), SerVal::Float(y)) | (SerVal::Float(y), SerVal::Int(x)) => {
            int_float_eq(*x, *y)
        }
        (SerVal::Bool(x), SerVal::Int(y)) | (SerVal::Int(y), SerVal::Bool(x)) => *x == (*y != 0),
        (SerVal::Bool(x), SerVal::Float(y)) | (SerVal::Float(y), SerVal::Bool(x)) => {
            (*x as u8 as f64) == *y
        }
        _ => false,
    }
}

fn int_float_eq(i: i128, f: f64) -> bool {
    if !f.is_finite() || f.fract() != 0.0 {
        return false;
    }
    const TWO_POW_127: f64 = 170141183460469231731687303715884105728.0;
    if !(f >= -TWO_POW_127 && f < TWO_POW_127) {
        return false;
    }
    f as i128 == i
}

// prostone @ leakd.fr
