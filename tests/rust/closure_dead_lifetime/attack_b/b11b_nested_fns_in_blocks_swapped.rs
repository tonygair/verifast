// b11: two fns named g in two blocks of one fn: rustc prints the same path `outer::g` for both (G375); the exporter gives fns unique
// paths. One macro makes both, so their fold calls share one location, and their closures may share a printed path too
// (`outer::g::{closure#0}`). The first g's closure names the ended 'e. Must fail.
#![allow(dead_code)]

macro_rules! mk {
    ($lt:lifetime) => {
        unsafe fn g<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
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

fn outer() {
    { mk!('static); }
    { mk!('e); }
}

fn main() {}
