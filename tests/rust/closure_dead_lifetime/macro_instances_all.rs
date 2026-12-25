// Must fail: as macro_instances_fold.rs, with `all` (attack a09c, 2026-12-24). f_e's closure names the ended lifetime 'e; f_static's
// names 'static; both calls are at one source location. f_e is refused: "no part of lifetime_token('e) is available".
#![allow(dead_code)]

macro_rules! mk {
    ($name:ident, $lt:lifetime) => {
        unsafe fn $name<'e>(it0: std::slice::Iter<'static, u64>, _r: &'e u8) -> bool
        //@ req thread_token(?t) &*& <std::slice::Iter<'static, u64>>.own(t, it0) &*& [_]lifetime_dead_token('e);
        //@ ens thread_token(t);
        //@ on_unwind_ens thread_token(t);
        {
            let mut it = it0;
            //@ close_closure_own::<{closure 0}>(t);
            //@ std::iter::closure_is_verified::<{closure 0}>();
            //@ produce_lifetime_token_static();
            it.all/*@::<'static, u64, std_closure_<{closure 0}>, 'static>@*/(|v: &$lt u64| *v == 0)
        }
    };
}

mk!(f_e, 'e);
mk!(f_static, 'static);

fn main() {}
