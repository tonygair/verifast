// b01: a09 (macro collision, fold), with a local lemma in f_e's body, before the call, whose name is f_static. verify_func sets
// Ast.rust_verifying_fn to the name of the function it verifies, and the local lemma is verified by verify_func too, which leaves the
// name at "f_static" for the rest of f_e's body. If the local lemma is allowed, the call in f_e looks up ("f_static", l): the empty
// list, and 'e (ended) is not held. Must fail. Accepted = HOLE.
#![allow(dead_code)]

macro_rules! mk {
    ($name:ident, $lt:lifetime) => {
        unsafe fn $name<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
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

mk!(f_e, 'e);
mk!(f_static, 'static);

fn main() {}
