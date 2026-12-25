// b08: as b01, inside a module: the other body is m::f_static, and the local lemma in m::f_e is named f_static (no duplicate at the
// crate's top level). If VeriFast qualifies the local lemma's name with the module ("m::f_static"), verify_func leaves
// Ast.rust_verifying_fn at m::f_static's key, and m::f_e's call finds the empty list: 'e (ended) not held. Must fail.
#![allow(dead_code)]

macro_rules! mk {
    ($name:ident, $lt:lifetime) => {
        pub unsafe fn $name<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
        //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
        //@ ens thread_token(t);
        //@ on_unwind_ens thread_token(t);
        {
            /*@
            lem f_static()
                req true;
                ens true;
            {
            }
            @*/
            //@ close_closure_own::<{closure 0}>(t);
            //@ close u64_own(t, 0);
            //@ produce_lifetime_token_static();
            it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &$lt u8| acc | (*x as u64))
        }
    };
}

pub mod m {
    #[allow(unused_imports)]
    use crate::*;
    mk!(f_e, 'e);
    mk!(f_static, 'static);
}

fn main() {}
