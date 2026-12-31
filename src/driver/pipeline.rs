// LeakD deobfuscator - leakd.fr

use std::collections::BTreeMap;

use crate::common::error::{MvError, Res};
use crate::loading::loader::Sample;
use crate::syntax::ast::*;
use crate::vm::vmdump::factory_kind;

pub struct Log {
    pub map: BTreeMap<String, String>,
    pub loader: Vec<String>,
}

impl Log {
    pub fn new() -> Log {
        Log {
            map: BTreeMap::new(),
            loader: Vec::new(),
        }
    }

    pub fn set(&mut self, key: &str, value: impl Into<String>) {
        self.map.insert(key.to_string(), value.into());
    }

    pub fn get(&self, key: &str) -> Option<&String> {
        self.map.get(key)
    }

    pub fn to_json(&self) -> String {
        let mut out = String::from("{\n");
        let mut first = true;
        for (k, v) in &self.map {
            if !first {
                out.push_str(",\n");
            }
            first = false;
            out.push_str("  ");
            out.push_str(&json_str(k));
            out.push_str(": ");
            out.push_str(&json_str(v));
        }
        if !self.loader.is_empty() {
            if !first {
                out.push_str(",\n");
            }
            out.push_str("  \"loader\": [");
            for (i, u) in self.loader.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&json_str(u));
            }
            out.push(']');
        }
        out.push_str("\n}\n");
        out
    }
}

fn json_str(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn is_cff_main(sample: &Sample) -> bool {
    let main = match sample.fields.get(&sample.main_name) {
        Some(m) => m.clone(),
        None => return false,
    };
    if factory_kind(&main) != Some(0) {
        return false;
    }
    let body = match &*main.k() {
        Kind::Function(f) => f.body.clone(),
        _ => return false,
    };
    if body.is_empty() {
        return false;
    }
    let out = {
        let k = body[0].k();
        match &*k {
            Kind::Return { exprs } if !exprs.is_empty() => {
                let ek = exprs[0].k();
                matches!(&*ek, Kind::Function(f) if f.is_vararg)
            }
            _ => false,
        }
    };
    out
}

pub fn has_vm(sample: &Sample) -> bool {
    !is_cff_main(sample) && sample.elements.iter().any(|e| factory_kind(e) == Some(7))
}

pub const MAX_BLOB_DEPTH: usize = 8;

fn is_empty_return(n: &Node) -> bool {
    let k = n.k();
    matches!(&*k, Kind::Return { exprs } if exprs.is_empty())
}

pub fn finish_body(mut body: Vec<Node>) -> Res<Vec<Node>> {
    while body.last().map(is_empty_return).unwrap_or(false) {
        body.pop();
    }
    crate::decompile::finalize::neutralize_probes(&body);
    body = crate::output::polish::polish(body);
    crate::output::regpressure::relieve(&mut body);
    crate::output::naming::assign_names(&body);
    crate::output::safety::check_scopes(&body)?;
    Ok(body)
}

pub fn finish_program(mut prog: Vec<Node>) -> Res<Vec<Node>> {
    while prog.last().map(is_empty_return).unwrap_or(false) {
        prog.pop();
    }
    crate::output::safety::check_scopes(&prog)?;
    Ok(prog)
}

pub fn deobfuscate_file(path: &str, log: &mut Log, depth: usize) -> Res<String> {
    let loaded = match crate::loading::detect::load_checked(path) {
        Ok(l) => l,
        Err(e) => {
            return Err(match e {
                crate::loading::detect::LoadError::Rejected(r) => {
                    MvError::Rejected(r.message.clone())
                }
                crate::loading::detect::LoadError::Io(io) => {
                    MvError::Runtime(format!("{}: {}", path, io))
                }
            })
        }
    };
    let mut sample = Sample::new(path, Some(loaded.raw.clone()), Some(loaded.ast.clone()))?;
    sample.resolve_permutation()?;
    crate::loading::constants::decode_constants(&mut sample)?;
    let pre = sample.pre.clone();
    drop(loaded);
    if has_vm(&sample) {
        log.set("mode", "vm");
        let body = deobfuscate_vm(sample, log, None)?;
        return finish_and_render(body, &pre, path, log, depth);
    }
    if !is_cff_main(&sample) {
        log.set("mode", "vm");
        let loop_elem = crate::vm::enginemono::find_loop_elem(&sample).ok();
        let body = deobfuscate_vm(sample, log, loop_elem)?;
        return finish_and_render(body, &pre, path, log, depth);
    }
    log.set("mode", "cff");
    let body = deobfuscate_cff_sample(sample, log)?;
    finish_and_render(body, &pre, path, log, depth)
}

fn finish_and_render(
    mut body: Vec<Node>,
    pre: &[Node],
    path: &str,
    log: &mut Log,
    depth: usize,
) -> Res<String> {
    crate::output::naming::clear_ast_nodes();
    crate::output::naming::clear_names();
    crate::vm::builtins_lua::clear_latin1_caches();
    crate::decompile::structure::clear_loop_maps();
    crate::decompile::finalize::clear_loop_maps();
    crate::vm::value::clear_registered_tables();
    crate::common::memory::alloc_collect();
    let mut dl = crate::output::stringdecode::DecodeLog::default();
    let decoded = crate::output::stringdecode::decode_strings(&mut body, Some(&mut dl));
    if decoded {
        body = crate::output::polish::polish(body);
        crate::output::regpressure::relieve(&mut body);
        crate::output::naming::assign_names(&body);
        crate::output::safety::check_scopes(&body)?;
    }
    log.set("stringdecode_pools", dl.pools.to_string());
    log.set("stringdecode_pool_entries", dl.pool_entries.to_string());
    log.set("stringdecode_pool_reads", dl.pool_reads.to_string());
    log.set("stringdecode_ciphers", dl.ciphers.to_string());
    log.set("stringdecode_cipher_calls", dl.cipher_calls.to_string());
    log.set("stringdecode_cipher_strings", dl.cipher_strings.to_string());
    if depth < MAX_BLOB_DEPTH {
        let tail = crate::driver::pipeblob::blob_tail(&body);
        if let Some((_, args)) = tail {
            if let Some(inner) =
                crate::driver::pipeblob::extract_blob(&body, log, depth, args.as_deref())?
            {
                return Ok(inner);
            }
        }
        if let Some(inner) = crate::driver::pipeblob::literal_blob(&body, log, depth)? {
            return Ok(inner);
        }
    }
    let mut render_body: Vec<Node> = pre.to_vec();
    render_body.extend(body);
    crate::common::memory::alloc_collect();
    let has_probe = walk_block(&render_body)
        .iter()
        .any(|n| matches!(&*n.k(), Kind::Str(s) if s.as_ref() == ":(%d*):"));
    let mut src = if has_probe {
        let raw = std::fs::read(path).unwrap_or_default();
        render_program(&render_body, &raw, log)
    } else {
        render_program(&render_body, &[], log)
    };
    if depth == 0 {
        let urls = crate::driver::pipeblob::loader_target(&src, log, 20);
        if !urls.is_empty() {
            let mut prefix = String::new();
            for u in &urls {
                prefix.push_str(&format!(
                    "-- [ LeakD ] loader: this script fetches {} at run time
",
                    u
                ));
            }
            prefix.push_str(&src);
            src = prefix;
        }
    }
    Ok(src)
}

pub fn render_program(body: &[Node], raw: &[u8], log: &mut Log) -> String {
    let has_probe = walk_block(body)
        .iter()
        .any(|n| matches!(&*n.k(), Kind::Str(s) if s.as_ref() == ":(%d*):"));
    if has_probe {
        let ranges = crate::output::sourceguard::same_line_ranges(body);
        if !ranges.is_empty() {
            let src = crate::common::py::latin1_to_string(raw);
            if let Ok(toks) = crate::syntax::parser::tokenize(&src) {
                let real: Vec<usize> = toks
                    .iter()
                    .filter(|t| t.kind != crate::syntax::parser::Tk::Eof)
                    .map(|t| t.pos)
                    .collect();
                if let (Some(a), Some(b)) = (real.first(), real.last()) {
                    let a = (*a).min(src.len());
                    let b = (*b).min(src.len());
                    if a <= b && !src[a..b].contains('\n') {
                        log.set(
                            "source_line_groups",
                            crate::output::sourceguard::same_line_total(&ranges).to_string(),
                        );
                        return crate::output::pretty::to_source_same_line(
                            body, "\t", 100, &ranges,
                        );
                    }
                }
            }
        }
    }
    crate::output::pretty::to_source(body, "\t", 100)
}

use crate::ir::var::FuncRef;

fn set_transient_calls(funcs: &[FuncRef]) {
    let cfgs: Vec<crate::ir::cfg::CFG> = funcs
        .iter()
        .filter_map(|f| f.borrow().cfg.clone())
        .collect();
    let names: std::collections::HashSet<String> = ["pcall", "xpcall", "bit32"]
        .iter()
        .map(|s| s.to_string())
        .collect();
    let redef = crate::ir::dataflow::chunk_redefines(cfgs.iter(), &names);
    let mut transient = std::collections::HashSet::new();
    if !(redef.contains("pcall") || redef.contains("xpcall")) {
        transient.insert("pcall".to_string());
        transient.insert("xpcall".to_string());
    }
    crate::ir::dataflow::set_transient_calls(transient);
    let mut fold = std::collections::HashSet::new();
    if !redef.contains("bit32") {
        fold.insert("bit32".to_string());
    }
    crate::ir::irpasses::set_fold_libs(fold);
}

pub fn decompile_functions(order: &[FuncRef]) -> Res<()> {
    for f in order.iter() {
        if f.borrow().native {
            continue;
        }
        crate::ir::irpasses::optimise_no_const(f);
        crate::ir::loops::recognise_loops(f);
        crate::ir::irpasses::optimise(f);
    }
    for f in order.iter().rev() {
        if f.borrow().native {
            continue;
        }
        let closed = crate::output::safety::closed_in_loops(f)
            .map_err(|e| MvError::Struct(e.to_string()))?;
        if let Some(cfg) = f.borrow().cfg.clone() {
            for b in cfg.blocks() {
                b.borrow_mut()
                    .stats
                    .retain(|st| !matches!(&*st.k(), Kind::Close { .. }));
            }
        }
        let live_in = crate::decompile::finalize::loop_carried(f);
        let mut body = crate::decompile::structure::structure(f).map_err(|e| {
            let fb = f.borrow();
            MvError::Struct(format!(
                "{} (frame {:?} key {:?} native {} params {})",
                e,
                fb.frame_id,
                fb.key,
                fb.native,
                fb.params.len()
            ))
        })?;
        crate::decompile::finalize::lower_residues(f, &mut body);
        let mut funcs: Vec<FuncRef> = vec![f.clone()];
        funcs.extend(f.borrow().children.clone());
        crate::output::naming::attach_closures(&funcs);
        crate::decompile::structure::unshare(&mut body, Some(f));
        crate::decompile::finalize::split_loop_vars(f, &body);
        crate::decompile::finalize::split_iteration_vars(f, &body, &closed, &live_in);
        crate::decompile::finalize::snapshot_iteration_captures(f, &body, &closed);
        let carried = crate::decompile::finalize::carried_by_stmt(f, &live_in);
        crate::decompile::finalize::declare_locals(f, &mut body, &carried);
        crate::decompile::finalize::relink_declarations(f, &body);
        let maps = crate::decompile::finalize::loop_maps(f);
        crate::output::safety::check_loop_captures(&body, &closed, Some(&maps.header_of))?;
        f.borrow_mut().body = Some(body);
        f.borrow_mut().cfg = None;
    }
    Ok(())
}

pub fn decompile_tree(main: &FuncRef) -> Res<(Vec<Node>, Vec<FuncRef>)> {
    crate::output::naming::clear_ast_nodes();
    crate::output::naming::clear_names();
    crate::vm::builtins_lua::clear_latin1_caches();
    crate::decompile::structure::clear_loop_maps();
    crate::decompile::finalize::clear_loop_maps();
    let subtree = crate::decompile::decomp::subtree(main);
    set_transient_calls(&subtree);
    let order = crate::decompile::decomp::analyse_tree(main);
    decompile_functions(&order)?;
    let body = main.borrow().body.clone().unwrap_or_default();
    let body = finish_body(body)?;
    Ok((body, order))
}

const PROLOGUE_HEADER: &str = "-- [ LeakD ] anti-tamper prologue\n";

pub fn deobfuscate_vm(sample: Sample, log: &mut Log, loop_elem: Option<i64>) -> Res<Vec<Node>> {
    let t0 = std::time::Instant::now();
    let (roots, objs) = crate::vm::vmdump::run_dump(&sample, true, loop_elem)?;
    let mut eng = crate::vm::engine::Engine::new(sample, roots, objs)?;
    let mut main_fr = match loop_elem {
        Some(elem) => crate::vm::enginemono::mono_lift_all(&mut eng, elem)?,
        None => eng.lift_all()?,
    };
    let max_passes = crate::vm::fox::MAX_PASSES;
    let mut npass = 0usize;
    let mut broke = false;
    for pass in 1..=max_passes {
        if eng.key_requests.is_empty() {
            broke = true;
            break;
        }
        npass = pass;
        let (main, _funcs, _bykey) =
            crate::decompile::decomp::build_tree(&mut eng, &main_fr, true)?;
        let (body, _order) = decompile_tree(&main)?;
        let src = to_source(&body, "\t", None);
        let requests = eng.key_requests.clone();
        crate::decompile::decomp::release_func_tree(&main);
        drop(main);
        drop(body);
        drop(_funcs);
        drop(_bykey);
        drop(_order);
        crate::output::naming::clear_ast_nodes();
        crate::decompile::structure::clear_loop_maps();
        crate::decompile::finalize::clear_loop_maps();
        crate::common::memory::alloc_collect();
        let new_keys = crate::vm::fox::evaluate_keys(&src, &requests, 60)?;
        if new_keys.is_empty() {
            broke = true;
            break;
        }
        if new_keys.keys().all(|k| eng.fox_keys.contains_key(k)) {
            return Err(MvError::Msg(
                "Fox VM: no progress on the prototype keys".into(),
            ));
        }
        eng.fox_keys.extend(new_keys);
        main_fr = if eng.mono_state.is_some() {
            crate::vm::enginemono::mono_resume_keyed(&mut eng)?
        } else {
            eng.resume_keyed()?
        };
    }
    if !broke {
        return Err(MvError::Msg(format!(
            "Fox VM: prototype keys still missing after {} passes",
            max_passes
        )));
    }
    crate::vm::enginemono::clear_compiled();
    let keys_used = !eng.fox_keys.is_empty();
    let (main, funcs, bykey) = crate::decompile::decomp::build_tree(&mut eng, &main_fr, false)?;
    let root_func = if keys_used {
        crate::vm::fox::real_program(&eng, &funcs, &bykey)
    } else {
        None
    };
    crate::decompile::decomp::release_frames(&main, &funcs, &bykey);
    drop(main_fr);
    if let Some(mut cp) = eng.coproc.take() {
        cp.close();
    }
    drop(eng);
    crate::vm::value::clear_registered_tables();
    crate::common::memory::alloc_collect();
    let t1 = std::time::Instant::now();
    let (mut body, order) = decompile_tree(&main)?;
    if keys_used {
        let root_node = root_func.as_ref().and_then(crate::output::naming::ast_node);
        let present = root_node
            .as_ref()
            .map(|n| walk_block(&body).iter().any(|x| std::rc::Rc::ptr_eq(x, n)))
            .unwrap_or(false);
        let node = if present {
            root_node.clone()
        } else {
            crate::vm::fox::tail_program(&body)
        };
        if let Some(node) = node {
            let (prog, prologue) = crate::vm::fox::split_program(&body, &node);
            body = finish_program(prog)?;
            log.set("fox_prologue", format!("{}{}", PROLOGUE_HEADER, prologue));
        }
    }
    let t2 = std::time::Instant::now();
    log.set(
        "vm",
        if loop_elem.is_some() {
            "2.0".to_string()
        } else if keys_used {
            "fox".to_string()
        } else {
            "cat".to_string()
        },
    );
    if keys_used {
        log.set("fox_passes", npass.to_string());
    }
    log.set(
        "lift_time",
        format!("{:.3}", t1.duration_since(t0).as_secs_f64()),
    );
    log.set(
        "decompile_time",
        format!("{:.3}", t2.duration_since(t1).as_secs_f64()),
    );
    log.set("functions", order.len().to_string());
    crate::decompile::decomp::release_func_tree(&main);
    drop(funcs);
    drop(bykey);
    drop(main);
    drop(root_func);
    drop(order);
    crate::common::memory::alloc_collect();
    Ok(body)
}

pub fn deobfuscate_cff_sample(sample: Sample, log: &mut Log) -> Res<Vec<Node>> {
    let t0 = std::time::Instant::now();
    let main = crate::flattening::cffpipe::deobfuscate_cff(&sample)?;
    let subtree = crate::decompile::decomp::subtree(&main);
    set_transient_calls(&subtree);
    let order = crate::decompile::decomp::analyse_tree(&main);
    decompile_functions(&order)?;
    let mut body = main.borrow().body.clone().unwrap_or_default();
    while body.last().map(is_empty_return).unwrap_or(false) {
        body.pop();
    }
    body = crate::output::polish::polish(body);
    crate::output::regpressure::relieve(&mut body);
    crate::output::naming::assign_names(&body);
    crate::output::safety::check_scopes(&body)?;
    log.set(
        "decompile_time",
        format!("{:.3}", t0.elapsed().as_secs_f64()),
    );
    log.set("functions", order.len().to_string());
    Ok(body)
}

// LeakD | leakd.fr
