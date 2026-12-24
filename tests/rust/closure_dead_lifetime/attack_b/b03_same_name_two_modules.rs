// b03: one macro, used in two modules and at the root, makes fns with the SAME name `f` (m1::f names the ended 'e; m2::f and f name
// 'static). The calls share one location. If the body key were the bare name, m1::f would see another body's list. Must fail.
#![allow(dead_code)]

macro_rules! mk {
    ($name:ident, $lt:lifetime) => {
        pub unsafe fn $name<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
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

mod m1 {
    mk!(f, 'e);
}

mod m2 {
    mk!(f, 'static);
}

mk!(f, 'static);

fn main() {}
