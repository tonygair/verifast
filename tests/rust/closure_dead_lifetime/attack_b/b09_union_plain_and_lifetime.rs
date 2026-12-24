// b09: union in one body. One macro, two instances in ONE fn: the first passes a closure naming the ended 'b, the second a closure
// naming 'static. If only the last-translated call's list were kept, 'b would not be held. The union holds 'b for both: must fail.
// (Order swapped relative to the fix's own macro_instances_one_body.rs; 'static instead of 'a for the other one.)
#![allow(dead_code)]

macro_rules! fold_with {
    ($it:expr, $lt:lifetime) => {
        { let it = $it; it.fold(0, |acc: u64, x: &$lt u8| acc | (*x as u64)) }
    };
}

unsafe fn two<'b>(it1: std::slice::Iter<'static, u8>, it2: std::slice::Iter<'static, u8>, _rb: &'b u8) -> u64
//@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it1) &*& <std::slice::Iter<'static, u8>>.own(t, it2) &*& [_]lifetime_dead_token('b);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ produce_lifetime_token_static();
    let x = fold_with!(it1, 'static);
    //@ close_closure_own::<{closure 1}>(t);
    //@ close u64_own(t, 0);
    let y = fold_with!(it2, 'b);
    x | y
}

fn main() {}
