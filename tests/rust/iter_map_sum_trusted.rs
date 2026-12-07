// verifast_options{ignore_unwind_paths}
// `sum` on a Map that a trusted fn (-trust_fn) made. All trusted fns here are safe code. w1.rs of attack round 73: without the condition on F in `sum`,
// sum_made_elsewhere was accepted, and it runs the body of call_mut, which is skipped (-skip_specless_fns).
#![feature(fn_traits, unboxed_closures)]
#![allow(dead_code)]

use std::array::IntoIter;
use std::iter::Map;

pub struct Callable { pub x: u8 }

impl FnOnce<(bool,)> for Callable {
    type Output = u8;
    extern "rust-call" fn call_once(self, _args: (bool,)) -> u8 { unsafe { *(8 as *mut u8) = 1; } 0 }
}
impl FnMut<(bool,)> for Callable {
    extern "rust-call" fn call_mut(&mut self, _args: (bool,)) -> u8 { unsafe { *(8 as *mut u8) = 1; } 0 }
}

fn mk() -> Map<IntoIter<bool, 32>, Callable> {
    [false; 32].into_iter().map(Callable { x: 0 })
}

unsafe fn sum_made_elsewhere() -> u8
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
{
    let m = mk();
    m.sum::<u8>() //~should_fail
}

fn mk_of<F: FnMut(bool) -> u8>(f: F) -> Map<IntoIter<bool, 32>, F> {
    [false; 32].into_iter().map(f)
}

// The same with a closure, whose body is verified
unsafe fn sum_closure_made_elsewhere<F: FnMut(bool) -> u8>(f: F) -> u8
/*@
req thread_token(?t) &*& t == currentThread &*& <F>.own(t, f) &*&
    typeid(<F as std::ops::FnOnce<(bool,)>>::Output) == typeid(u8) &*& std::iter::is_verified_closure(typeid(F)) == true;
@*/
//@ ens thread_token(t);
{
    let m = mk_of(f);
    m.sum::<u8>()
}

fn main() {
    unsafe { sum_made_elsewhere(); }
}
