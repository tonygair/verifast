// Must fail: two instances of one macro put two calls of `fold` at one source location. In f_e the closure names the fn's lifetime
// 'e, which has ended (as held_lifetimes.rs's a08); in f_static it names 'static (nothing to hold). The lifetimes to hold are kept per
// calling body and location, so f_e must hold 'e and is refused: "no part of lifetime_token('e) is available".
// (Attack a09, 2026-12-24: when they were kept per location only, the instance translated last gave its empty list to both: 0 errors.)
#![allow(dead_code)]

macro_rules! mk {
    ($name:ident, $lt:lifetime) => {
        unsafe fn $name<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
        //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
        //@ ens thread_token(t);
        //@ on_unwind_ens thread_token(t);
        {
            //@ close_closure_own::<{closure 0}>(t);
            //@ close u64_own(t, 0);
            //@ produce_lifetime_token_static();
            it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &$lt u8| acc | (*x as u64))
        }
    };
}

mk!(f_e, 'e);
mk!(f_static, 'static);

fn main() {}
