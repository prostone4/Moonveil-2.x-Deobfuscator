// by prostone

pub fn alloc_collect() {
    #[cfg(windows)]
    unsafe {
        extern "C" {
            fn mi_collect(force: bool);
        }
        mi_collect(true);
    }
}

// Powered by LeakD
