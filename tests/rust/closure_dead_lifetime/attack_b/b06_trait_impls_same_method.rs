// b06: one macro makes `impl Tr for X` for two types; each impl's method has the fold call, at one location. A's names the ended 'e.
// Must fail.
#![allow(dead_code)]

pub trait Tr {
    unsafe fn f<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64;
    //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
    //@ ens thread_token(t);
    //@ on_unwind_ens thread_token(t);
}

pub struct A;
pub struct B;
pub struct C;

macro_rules! mk {
    ($ty:ty, $lt:lifetime) => {
        impl Tr for $ty {
            unsafe fn f<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
            //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
            //@ ens thread_token(t);
            //@ on_unwind_ens thread_token(t);
            {
                //@ close_closure_own::<{closure 0}>(t);
                //@ close u64_own(t, 0);
                //@ produce_lifetime_token_static();
                it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &$lt u8| acc | (*x as u64))
            }
        }
    };
}

mk!(B, 'static);
mk!(A, 'e);
mk!(C, 'static);

fn main() {}
