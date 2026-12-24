// b12: the stale Ast.rust_verifying_fn after a local lemma (verify_func sets it, and does not restore it), aimed at a body that
// has an entry in rust_calls_holding_lifetimes but whose name is free for a local lemma: a fn without a spec, skipped by
// -skip_specless_fns. One macro puts both fold calls at one location. f_e (with spec) names the ended 'e; f_s (no spec) names
// 'static, so the entry ("f_s", l) is []. f_e declares a local lemma f_s before its call: if the duplicate-name check does not see
// the skipped f_s, the call looks up ("f_s", l) and holds nothing. Must fail. Accepted = HOLE.
#![allow(dead_code)]

macro_rules! fold_with {
    ($it:expr, $c:expr) => {
        $it.fold(0, $c)
    };
}

fn f_s(it: std::slice::Iter<'static, u8>) -> u64 {
    fold_with!(it, |acc: u64, x: &'static u8| acc | (*x as u64))
}

unsafe fn f_e<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
//@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    /*@
    lem f_s()
        req true;
        ens true;
    {
    }
    @*/
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ produce_lifetime_token_static();
    fold_with!(it, |acc: u64, x: &'e u8| acc | (*x as u64))
}

fn main() {}
