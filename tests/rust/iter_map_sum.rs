// verifast_options{ignore_unwind_paths}
// `array.into_iter().map(|i| ..).sum::<u8>()`, as in Chars::advance_by. Nothing is known about the values, and the closure's body is verified.
#![allow(dead_code)]

struct W<'a> { x: &'a u8 }

impl<'a> W<'a> {
    unsafe fn sum(a: [bool; 32]) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        a.into_iter().map(|i| i as u8).sum::<u8>()
    }

    unsafe fn sum_value(a: [bool; 32]) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result <= 32; //~should_fail
    {
        //@ close_closure_own::<{closure 0}>(t);
        a.into_iter().map(|i| i as u8).sum::<u8>()
    }

    unsafe fn consistent(a: [bool; 32])
    //@ req thread_token(?t);
    //@ ens false; //~should_fail
    {
        //@ close_closure_own::<{closure 0}>(t);
        let _r = a.into_iter().map(|i| i as u8).sum::<u8>();
        //@ leak thread_token(t);
    }

    // The closure's body is verified.
    unsafe fn bad_closure(a: [bool; 32]) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        a.into_iter().map(|i| { unsafe { *(8 as *mut u8) = 1; } i as u8 }).sum::<u8>() //~should_fail
    }
}

// Any function that can be called with a bool
unsafe fn sum_generic<F: FnMut(bool) -> u8>(a: [bool; 32], f: F) -> u8
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
{
    a.into_iter().map(f).sum::<u8>()
}

// The ownership of the function is needed.
unsafe fn f_not_owned<F: FnMut(bool) -> u8>(a: [bool; 32], f: F) -> u8
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    a.into_iter().map(f).sum::<u8>() //~should_fail
}

// A crate's own `Sum` for u8, over a type of its own. This test is run with -skip_specless_fns, so its body is not verified.
struct Local { b: bool }

impl std::iter::Sum<Local> for u8 {
    fn sum<I: Iterator<Item = Local>>(_iter: I) -> u8 {
        unsafe { *(8 as *mut u8) = 1; }
        0
    }
}

unsafe fn local_sum<F: FnMut(bool) -> Local>(a: [bool; 32], f: F) -> u8
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
{
    a.into_iter().map(f).sum::<u8>() //~should_fail
}

// A crate's own type as the result
struct Small { n: u8 }
//@ pred <Small>.own(t, s) = s.n < 10;

impl std::iter::Sum<u8> for Small {
    fn sum<I: Iterator<Item = u8>>(_iter: I) -> Small {
        Small { n: 200 }
    }
}

unsafe fn small_sum(a: [bool; 32]) -> Small
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    a.into_iter().map(|i| i as u8).sum::<Small>() //~should_fail
}

fn main() {}
