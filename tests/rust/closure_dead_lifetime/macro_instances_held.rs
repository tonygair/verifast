// Positive: the macro instances of macro_instances_fold.rs, macro_instances_all.rs and macro_instances_one_body.rs, with every
// lifetime that a closure names held by the caller. Accepted (0 errors).
#![allow(dead_code)]

macro_rules! mk_fold {
    ($name:ident, $lt:lifetime) => {
        unsafe fn $name<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
        //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [?qe]lifetime_token('e);
        //@ ens thread_token(t) &*& [qe]lifetime_token('e);
        //@ on_unwind_ens thread_token(t) &*& [qe]lifetime_token('e);
        {
            //@ close_closure_own::<{closure 0}>(t);
            //@ std::iter::closure_is_verified::<{closure 0}>();
            //@ close u64_own(t, 0);
            //@ produce_lifetime_token_static();
            it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &$lt u8| acc | (*x as u64))
        }
    };
}

mk_fold!(fold_e, 'e);
mk_fold!(fold_static, 'static);

macro_rules! mk_all {
    ($name:ident, $lt:lifetime) => {
        unsafe fn $name<'e>(it0: std::slice::Iter<'static, u64>, _r: &'e u8) -> bool
        //@ req thread_token(?t) &*& <std::slice::Iter<'static, u64>>.own(t, it0) &*& [?qe]lifetime_token('e);
        //@ ens thread_token(t) &*& [qe]lifetime_token('e);
        //@ on_unwind_ens thread_token(t) &*& [qe]lifetime_token('e);
        {
            let mut it = it0;
            //@ close_closure_own::<{closure 0}>(t);
            //@ std::iter::closure_is_verified::<{closure 0}>();
            //@ produce_lifetime_token_static();
            it.all/*@::<'static, u64, std_closure_<{closure 0}>, 'static>@*/(|v: &$lt u64| *v == 0)
        }
    };
}

mk_all!(all_e, 'e);
mk_all!(all_static, 'static);

macro_rules! fold_with {
    ($it:expr, $lt:lifetime) => {
        { let it = $it; it.fold(0, |acc: u64, x: &$lt u8| acc | (*x as u64)) }
    };
}

unsafe fn two<'a, 'b>(it1: std::slice::Iter<'static, u8>, it2: std::slice::Iter<'static, u8>, _ra: &'a u8, _rb: &'b u8) -> u64
//@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it1) &*& <std::slice::Iter<'static, u8>>.own(t, it2) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    //@ close u64_own(t, 0);
    //@ produce_lifetime_token_static();
    let x = fold_with!(it1, 'a);
    //@ close_closure_own::<{closure 1}>(t);
    //@ std::iter::closure_is_verified::<{closure 1}>();
    //@ close u64_own(t, 0);
    let y = fold_with!(it2, 'b);
    x | y
}

mod m {
    // A body inside a module: its name, as VeriFast names its function, must be found as the key.
    pub unsafe fn in_mod<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
    //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [?qe]lifetime_token('e);
    //@ ens thread_token(t) &*& [qe]lifetime_token('e);
    //@ on_unwind_ens thread_token(t) &*& [qe]lifetime_token('e);
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ std::iter::closure_is_verified::<{closure 0}>();
        //@ close u64_own(t, 0);
        //@ produce_lifetime_token_static();
        it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &'e u8| acc | (*x as u64))
    }
}

fn main() {}
