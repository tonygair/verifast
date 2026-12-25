// b04: one macro makes an inherent method `f` on two types (A's names the ended 'e, B's names 'static). Same method name, same
// location, different impls. Must fail.
#![allow(dead_code)]

pub struct A;
pub struct B;

macro_rules! mk {
    ($ty:ty, $lt:lifetime) => {
        impl $ty {
            pub unsafe fn f<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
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
mk!(A2, 'static);

pub struct A2;

fn main() {}
