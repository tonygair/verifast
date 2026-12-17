// A closure that is not verified (here because it captures something) cannot be passed inside another type either (G231). Calls were
// checked only for closures that are themselves type arguments, and the ownership of an unverified closure could be made from nothing.

#![allow(dead_code)]

pub trait Go {
    unsafe fn go(self);
    //@ req thread_token(?t) &*& <Self>.own(t, self);
    //@ ens thread_token(t);
}

impl<F: FnOnce()> Go for (F,) {
    unsafe fn go(self)
    //@ req thread_token(?t) &*& <(F,)>.own(t, self);
    //@ ens thread_token(t);
    {
        //@ open_tuple_1_own::<F>(t, self);
        //@ close_tuple_0_own(t);
        (self.0)();
        //@ leak < <F as std::ops::FnOnce<()>>::Output>.own(_, _);
    }
}

// The ownership of the closure cannot be made.
unsafe fn in_tuple(x: usize)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let w = (move || { unsafe { *(x as *mut u8) = 1; } },);
    //@ close_tuple_1_own::<std_opaque_closure_<{closure 0}, ()>>(t, w); //~should_fail
    w.go()
}

// And the call is refused, whatever it asks for.
unsafe fn take<T>(x: *const T)
//@ req true;
//@ ens true;
{
}

unsafe fn in_tuple2(x: usize)
//@ req true;
//@ ens true;
{
    let w = (move || { unsafe { *(x as *mut u8) = 1; } },);
    take(&raw const w); //~should_fail
}

struct Wrap<F> { f: F }

unsafe fn in_struct(x: usize)
//@ req true;
//@ ens true;
{
    let w = Wrap { f: move || { unsafe { *(x as *mut u8) = 1; } } };
    take(&raw const w); //~should_fail
}

unsafe fn in_ptr(x: usize)
//@ req true;
//@ ens true;
{
    let w = move || { unsafe { *(x as *mut u8) = 1; } };
    let p = &raw const w;
    take(&raw const p); //~should_fail
}

unsafe fn in_option(x: usize)
//@ req true;
//@ ens true;
{
    let w = Some(move || { unsafe { *(x as *mut u8) = 1; } });
    take(&raw const w); //~should_fail
}

// A verified closure can be passed inside another type.
unsafe fn verified()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let w = (|| {},);
    //@ close_closure_own::<{closure 0}>(t);
    //@ close_tuple_1_own::<std_closure_<{closure 0}>>(t, w);
    w.go()
}

fn main() {}
