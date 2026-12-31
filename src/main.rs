// LeakD - made by prostone

use std::io::Read;

fn main() {
    unsafe {
        libmimalloc_sys::mi_option_set(15, 0);
    }
    let child = std::thread::Builder::new()
        .stack_size(1024 * 1024 * 1024)
        .spawn(real_main)
        .expect("spawn worker");
    let code = child.join().unwrap_or(3);
    std::process::exit(code);
}

fn real_main() -> i32 {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 3 && args[1] == "parse" {
        let mut raw = Vec::new();
        std::fs::File::open(&args[2])
            .unwrap()
            .read_to_end(&mut raw)
            .unwrap();
        let src = moonveil::common::py::latin1_to_string(&raw);
        match moonveil::syntax::parser::parse(&src) {
            Ok(stmts) => {
                let out = moonveil::syntax::ast::to_source(&stmts, "\t", None);
                print!("{}", out);
            }
            Err(e) => {
                eprintln!("parse error: {}", e);
                return 1;
            }
        }
        return 0;
    }
    if args.len() >= 3 && args[1] == "deobf" {
        return deobf_cmd(&args[2..]);
    }
    eprintln!(
        "usage: moonveil deobf <sample.lua> [-o out.lua] [--prologue side.lua] [--log log.json]"
    );
    eprintln!("       moonveil parse <file.lua>");
    2
}

fn deobf_cmd(rest: &[String]) -> i32 {
    let sample = match rest.first() {
        Some(s) => s.clone(),
        None => return 2,
    };
    let mut out: Option<String> = None;
    let mut prologue: Option<String> = None;
    let mut logpath: Option<String> = None;
    let mut i = 1;
    while i < rest.len() {
        match rest[i].as_str() {
            "-o" | "--output" => {
                i += 1;
                out = rest.get(i).cloned();
            }
            "--prologue" => {
                i += 1;
                prologue = rest.get(i).cloned();
            }
            "--log" => {
                i += 1;
                logpath = rest.get(i).cloned();
            }
            other => {
                eprintln!("unknown argument: {}", other);
                return 2;
            }
        }
        i += 1;
    }
    let mut log = moonveil::driver::pipeline::Log::new();
    let t0 = std::time::Instant::now();
    let code = match moonveil::driver::pipeline::deobfuscate_file(&sample, &mut log, 0) {
        Ok(c) => c,
        Err(e) => {
            log.set("time", format!("{:.3}", t0.elapsed().as_secs_f64()));
            if let Some(path) = &logpath {
                let _ = std::fs::write(path, log.to_json());
            }
            eprintln!("failed: {}", e);
            return 1;
        }
    };
    log.set("time", format!("{:.3}", t0.elapsed().as_secs_f64()));
    if let Some(path) = &prologue {
        if let Some(p) = log.get("fox_prologue") {
            if let Err(e) = std::fs::write(path, p.as_bytes()) {
                eprintln!("prologue write failed: {}", e);
            }
        }
    }
    if let Some(path) = &logpath {
        let _ = std::fs::write(path, log.to_json());
    }
    let code = moonveil::output::labels::dedup_leakd_labels(&code);
    match &out {
        Some(path) => match std::fs::write(path, code.as_bytes()) {
            Ok(()) => {
                let mode = log.get("mode").cloned().unwrap_or_default();
                println!(
                    "done: {} ({}, {:.1}s)",
                    path,
                    mode,
                    t0.elapsed().as_secs_f64()
                );
                0
            }
            Err(e) => {
                eprintln!("write failed: {}", e);
                1
            }
        },
        None => {
            print!("{}", code);
            0
        }
    }
}

// leakd.fr
