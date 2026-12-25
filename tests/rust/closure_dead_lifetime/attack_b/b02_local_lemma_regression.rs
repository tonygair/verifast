// b02 (positive; regression probe): one fn, no macro, a local lemma before a fold call whose closure names the fn's lifetime 'e,
// which the caller holds. Correct and accepted on the unfixed base (the hold finds 'e). On the fix, the local lemma leaves
// Ast.rust_verifying_fn at "lem_x", so the call looks up ("lem_x", l), finds no entry and is refused (fail closed): a completeness
// regression, not a hole.
#![allow(dead_code)]

unsafe fn g_e<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
//@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [?qe]lifetime_token('e);
//@ ens thread_token(t) &*& [qe]lifetime_token('e);
//@ on_unwind_ens thread_token(t) &*& [qe]lifetime_token('e);
{
    /*@
    lem lem_x()
        req true;
        ens true;
    {
    }
    @*/
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ produce_lifetime_token_static();
    it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &'e u8| acc | (*x as u64))
}

fn main() {}
