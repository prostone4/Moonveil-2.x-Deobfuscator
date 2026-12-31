// prostone - leakd.fr

pub mod common;
pub mod decompile;
pub mod driver;
pub mod flattening;
pub mod ir;
pub mod loading;
pub mod output;
pub mod syntax;
pub mod vm;

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

// Made by prostone - leakd.fr
