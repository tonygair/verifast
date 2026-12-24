// b05: inherent impls of ONE generic struct at two type arguments (S<u8>, S<u16>), each with a method `f`, made by one macro.
// rustc names them `S::<u8>::f` and `S::<u16>::f`; if any stage drops the type arguments, they share one name. S<u8>'s names the
// ended 'e. Must fail.
#![allow(dead_code)]

pub struct S<T>(T);

macro_rules! mk {
    ($arg:ty, $lt:lifetime) => {
        impl S<$arg> {
            pub unsafe fn f<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
            //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
            //@ ens thread_token(t);
            //@ on_unwind_ens thread_token(t);
            {
                //@ close_closure_own::<{closure 0}>(t);
                //@ close u64_own(t, 0);
                //@ produce_lifetime_token_static();
                it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &$lt u8| acc | (*x as u64))
            }
        }
    };
}

mk!(u16, 'static);
mk!(u8, 'e);
mk!(u32, 'static);

fn main() {}
