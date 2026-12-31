// By LeakD - leakd.fr

use crate::common::error::{MvError, Res};
use crate::decompile::decomp::{self, Func};
use crate::flattening::cffir::{CFFFrameRef, Converter};
use crate::ir::var::FuncRef;
use crate::loading::loader::Sample;

fn frame_lookup(funcs: &[(u64, FuncRef)], n: u64) -> Option<FuncRef> {
    funcs
        .iter()
        .find(|(id, _)| *id == n)
        .map(|(_, f)| f.clone())
}

pub fn build_cff_tree(conv: &Converter, main_frame: &CFFFrameRef) -> Res<FuncRef> {
    let mut all: Vec<FuncRef> = Vec::new();
    let mut by_frame: Vec<(u64, FuncRef)> = Vec::new();
    for fr in &conv.frames {
        let f = Func::new();
        {
            let fb = fr.borrow();
            let mut fd = f.borrow_mut();
            fd.frame = Some(fb.data.clone());
            fd.frame_id = Some(fb.data.borrow().n);
            fd.frame_vararg = fb.is_vararg;
            fd.key = fb.key;
            fd.cfg = fb.cfg.clone();
        }
        by_frame.push((fr.borrow().data.borrow().n, f.clone()));
        all.push(f);
    }
    for (parent, kids) in &conv.children {
        let pid = parent.borrow().data.borrow().n;
        let p = match frame_lookup(&by_frame, pid) {
            Some(p) => p,
            None => continue,
        };
        for (_, ch) in kids {
            let cid = ch.borrow().data.borrow().n;
            let c = match frame_lookup(&by_frame, cid) {
                Some(c) => c,
                None => continue,
            };
            c.borrow_mut().parent = Some(p.clone());
            p.borrow_mut().add_child(c);
        }
    }
    decomp::link_captures(&all)?;
    let mid = main_frame.borrow().data.borrow().n;
    match frame_lookup(&by_frame, mid) {
        Some(f) => Ok(f),
        None => Err(MvError::Decomp(
            "main frame is not part of the converted tree".into(),
        )),
    }
}

pub fn deobfuscate_cff(sample: &Sample) -> Res<FuncRef> {
    let mut conv = Converter::new(sample);
    let main_frame = conv.run()?;
    build_cff_tree(&conv, &main_frame)
}

// Coded by prostone
