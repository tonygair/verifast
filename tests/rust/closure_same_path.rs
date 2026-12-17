// SOUNDNESS (G221): rustc gives the fns `f` of these two impls the same path, `<T as Tr>::f`, since the second one is for a
// struct named T, and so their closures. The first f is verified. Its closure is not (it is in a generic fn), so it may not
// be passed. It was taken for the closure of the second f.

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
        it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, _x| { unsafe { *(8 as *mut u8) = 1; } acc }) //~should_fail
    }
}

pub struct T { x: u8 }

impl Tr for T {
    unsafe fn f<'a>(it: std::slice::Iter<'a, u8>) -> u64 { it.fold(0, |acc, _x| acc) }
}

fn main() {}
