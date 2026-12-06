// SOUNDNESS (G234): the preprocessor replaces the text `alloc(Layout::new::<T>()) as *mut T` by an allocation, whatever this
// alloc is.

use std::alloc::Layout;

unsafe fn alloc(_layout: Layout) -> *mut u8
//@ req true;
//@ ens true;
{
    8 as *mut u8
}

unsafe fn go()
//@ req true;
//@ ens true;
{
    let p = alloc(Layout::new::<u8>()) as *mut u8; //~should_fail
    if p.is_null() {
        std::process::abort();
    }
    *p = 1;
    std::process::abort();
}

fn main() {
    unsafe { go() }
}
