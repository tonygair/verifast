// SOUNDNESS (G221): rustc gives the fns `f` of these two impls the same path, `<T as Tr>::f`, since the second one is for a
// struct named T, and so their closures. The first f is verified. Its closure was not (it is in a generic fn), so it could not
// be passed. It was taken for the closure of the second f. Since 2026-12-23 it is verified (closure_capture/), as a closure in a
// generic item: its type, std_capturing_closure_0_<Id, Args>, is not the std_closure_ that the ghost argument names, and its
// body's write is refused.

#![feature(specialization)]
#![allow(dead_code, incomplete_features)]

pub trait Tr {
    unsafe fn f<'a>(it: std::slice::Iter<'a, u8>) -> u64;
}

impl<T> Tr for T {
    default unsafe fn f<'a>(it: std::slice::Iter<'a, u8>) -> u64
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
    //@ ens thread_token(t) &*& [q]lifetime_token('a);
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ close u64_own(t, 0);
        it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, _x| { //~should_fail
            unsafe { *(8 as *mut u8) = 1; } //~should_fail
            acc })
    }
}

pub struct T { x: u8 }

impl Tr for T {
    unsafe fn f<'a>(it: std::slice::Iter<'a, u8>) -> u64 { it.fold(0, |acc, _x| acc) }
}

fn main() {}
