// SOUNDNESS (G234): as rewrite_alloc.rs, with std's alloc but another Layout: the memory has no bytes.

use std::alloc::alloc;

struct Layout;

impl Layout {
    unsafe fn new<T>() -> std::alloc::Layout
    //@ req true;
    //@ ens true;
    {
        std::alloc::Layout::new::<()>()
    }
}

unsafe fn go()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<u64>()) as *mut u64; //~should_fail
    if p.is_null() {
        std::process::abort();
    }
    *p = 1;
    std::process::abort();
}

fn main() {
    unsafe { go() }
}
