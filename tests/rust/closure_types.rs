// Each closure has a type of its own (G230). When all closures had the type `()`, facts about one closure's type also held for another
// closure and for `()`, and so `false` could be proved.

#![allow(dead_code)]

// Two closures have different output types.
unsafe fn out_u8<F: FnOnce() -> u8>(f: F)
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u8);
{
}

unsafe fn out_u16<F: FnOnce() -> u16>(f: F)
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& typeid(<F as std::ops::FnOnce<()>>::Output) == typeid(u16);
{
}

unsafe fn two_closures()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    out_u8(|| 1u8);
    //@ assert typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(u8);
    //@ close_closure_own::<{closure 1}>(t);
    out_u16(|| 2u16);
    //@ assert typeid(<std_closure_<{closure 1}> as std::ops::FnOnce<()>>::Output) == typeid(u16);
    //@ assert typeid(u8) == typeid(u16); //~should_fail
}

// The closures of different functions are different too.
unsafe fn one_closure()
//@ req thread_token(?t);
//@ ens thread_token(t) &*& typeid(<std_closure_<{closure 0}> as std::ops::FnOnce<()>>::Output) == typeid(u16);
{
    //@ close_closure_own::<{closure 0}>(t);
    out_u16(|| 3u16);
}

unsafe fn another_closure()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    one_closure();
    //@ close_closure_own::<{closure 0}>(t);
    out_u8(|| 4u8);
    //@ assert typeid(u8) == typeid(u16); //~should_fail
}

// A number is not the identity of any closure (G277).
unsafe fn number()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    //@ close_closure_own::<0>(t);
    out_u8(|| 5u8); //~should_fail
}

// A closure and `()`
pub trait Tr { type A; }
impl Tr for () { type A = u8; }
impl<F: FnOnce() -> bool> Tr for F { type A = u16; }

unsafe fn learn8<F: Tr<A = u8>>(f: F)
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& typeid(<F as Tr>::A) == typeid(u8);
{
}

unsafe fn learn16<F: Tr<A = u16>>(f: F)
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& typeid(<F as Tr>::A) == typeid(u16);
{
}

unsafe fn closure_and_unit()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    //@ close_tuple_0_own(t);
    learn8(());
    //@ close_closure_own::<{closure 0}>(t);
    learn16(|| true);
    //@ assert typeid(u8) == typeid(u16); //~should_fail
}

// A variable that holds a closure
unsafe fn variable()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let c = || 2u8;
    //@ close_closure_own::<{closure 0}>(t);
    out_u8(c);
}

fn main() {}
