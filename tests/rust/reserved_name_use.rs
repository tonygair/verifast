// SOUNDNESS (G226): for rustc, VeriFast_alloc below is m::bad. But the helper fn that the preprocessor adds shadows a glob
// import, so for VeriFast it was an allocation.

use std::alloc::{alloc, Layout};

mod m {
    pub use super::bad as VeriFast_alloc;
}
use m::*;

pub fn bad<T, A, L>(_alloc: A, _new: L) -> *mut T
{
    8 as *mut T
}

unsafe fn go()
//@ req true;
//@ ens true;
{
    let p = VeriFast_alloc::<u8, _, _>(alloc, Layout::new::<u8>); //~should_fail
    if p.is_null() {
        std::process::abort();
    }
    *p = 1;
    std::process::abort();
}

fn main() {
    unsafe { go() }
}
