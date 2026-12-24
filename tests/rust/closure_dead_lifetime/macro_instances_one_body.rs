// Must fail: two instances of one macro in ONE body put two calls of `fold` at one source location. The first instance's closure
// names 'b, which has ended; the second's names 'a (held by the caller). The calls of one body at one location share one list, the
// union of theirs, so 'b is held for both and the fn is refused: "no part of lifetime_token('b) is available".
// (When the lists were kept per location only, the call translated last gave ['a] to both: 0 errors.)
#![allow(dead_code)]

macro_rules! fold_with {
    ($it:expr, $lt:lifetime) => {
        { let it = $it; it.fold(0, |acc: u64, x: &$lt u8| acc | (*x as u64)) }
    };
}

unsafe fn two<'a, 'b>(it1: std::slice::Iter<'static, u8>, it2: std::slice::Iter<'static, u8>, _ra: &'a u8, _rb: &'b u8) -> u64
//@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it1) &*& <std::slice::Iter<'static, u8>>.own(t, it2) &*& [?qa]lifetime_token('a) &*& [_]lifetime_dead_token('b);
//@ ens thread_token(t) &*& [qa]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ produce_lifetime_token_static();
    let x = fold_with!(it1, 'b);
    //@ close_closure_own::<{closure 1}>(t);
    //@ close u64_own(t, 0);
    let y = fold_with!(it2, 'a);
    x | y
}

fn main() {}
