// SOUNDNESS (G234): as rewrite_alloc.rs, for `dealloc(p as *mut u8, Layout::new::<T>())`.

use std::alloc::{alloc, handle_alloc_error, Layout};

unsafe fn dealloc(_p: *mut u8, _layout: Layout)
//@ req false;
//@ ens true;
{
    *(8 as *mut u8) = 1;
}

unsafe fn go()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<u8>()) as *mut u8;
    if p.is_null() {
        handle_alloc_error(Layout::new::<u8>());
    }
    dealloc(p as *mut u8, Layout::new::<u8>()); //~should_fail
}

fn main() {
    unsafe { go() }
}
