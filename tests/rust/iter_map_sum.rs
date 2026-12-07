// verifast_options{ignore_unwind_paths}
// `array.into_iter().map(|i| ..).sum::<u8>()`, as in Chars::advance_by. Nothing is known about the values, and the closure's body is verified.
#![feature(fn_traits, unboxed_closures)]
#![allow(dead_code)]

struct W<'a> { x: &'a u8 }

impl<'a> W<'a> {
    unsafe fn sum(a: [bool; 32]) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ std::iter::closure_is_verified::<{closure 0}>();
        a.into_iter().map(|i| i as u8).sum::<u8>()
    }

    unsafe fn sum_value(a: [bool; 32]) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result <= 32; //~should_fail
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ std::iter::closure_is_verified::<{closure 0}>();
        a.into_iter().map(|i| i as u8).sum::<u8>()
    }

    unsafe fn consistent(a: [bool; 32])
    //@ req thread_token(?t);
    //@ ens false; //~should_fail
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ std::iter::closure_is_verified::<{closure 0}>();
        let _r = a.into_iter().map(|i| i as u8).sum::<u8>();
        //@ leak thread_token(t);
    }

    // The closure's body is verified.
    unsafe fn bad_closure(a: [bool; 32]) -> u8
    //@ req thread_token(?t);
    //@ ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ std::iter::closure_is_verified::<{closure 0}>();
        a.into_iter().map(|i| { unsafe { *(8 as *mut u8) = 1; } i as u8 }).sum::<u8>() //~should_fail
    }
}

// Any function that can be called with a bool, if it is known to be a closure whose body is verified
unsafe fn sum_generic<F: FnMut(bool) -> u8>(a: [bool; 32], f: F) -> u8
//@ req thread_token(?t) &*& <F>.own(t, f) &*& std::iter::is_verified_closure(typeid(F)) == true;
//@ ens thread_token(t);
{
    a.into_iter().map(f).sum::<u8>()
}

// It isn't known for every F. (Until this rule asked for it, this fn was accepted.)
unsafe fn sum_unknown<F: FnMut(bool) -> u8>(a: [bool; 32], f: F) -> u8
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
{
    a.into_iter().map(f).sum::<u8>() //~should_fail
}

// The ownership of the function is needed.
unsafe fn f_not_owned<F: FnMut(bool) -> u8>(a: [bool; 32], f: F) -> u8
//@ req thread_token(?t) &*& std::iter::is_verified_closure(typeid(F)) == true;
//@ ens thread_token(t);
{
    a.into_iter().map(f).sum::<u8>() //~should_fail
}

// A type of the program's own that can be called. This test is run with -skip_specless_fns, so its body is not verified (G381).
struct Callable { x: u8 }
//@ pred <Callable>.own(t, l) = true;

impl FnOnce<(bool,)> for Callable {
    type Output = u8;
    extern "rust-call" fn call_once(self, _args: (bool,)) -> u8 { unsafe { *(8 as *mut u8) = 1; } 0 }
}
impl FnMut<(bool,)> for Callable {
    extern "rust-call" fn call_mut(&mut self, _args: (bool,)) -> u8 { unsafe { *(8 as *mut u8) = 1; } 0 }
}

unsafe fn own_callable(a: [bool; 32]) -> u8
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let l = Callable { x: 0 };
    //@ close Callable_own(t, l);
    a.into_iter().map(l).sum::<u8>() //~should_fail
}

// The lemma says nothing about another type.
unsafe fn own_callable_lemma(a: [bool; 32]) -> u8
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    let l = Callable { x: 0 };
    //@ close Callable_own(t, l);
    //@ std::iter::closure_is_verified::<Callable>();
    a.into_iter().map(l).sum::<u8>() //~should_fail
}

// `sum` asks for a verified closure too: the Map can come from code that is not verified, here `main` (w2.rs of attack round 73).
fn sum_given(m: std::iter::Map<std::array::IntoIter<bool, 32>, Callable>) -> u8
//@ req thread_token(?t) &*& <std::iter::Map<std::array::IntoIter<bool, 32>, Callable>>.own(t, m);
//@ ens thread_token(t) &*& <u8>.own(t, result);
{
    let r = m.sum::<u8>(); //~should_fail
    //@ close u8_own(t, r);
    r
}

unsafe fn sum_given_closure<F: FnMut(bool) -> u8>(m: std::iter::Map<std::array::IntoIter<bool, 32>, F>) -> u8
/*@
req thread_token(?t) &*& <std::iter::Map<std::array::IntoIter<bool, 32>, F>>.own(t, m) &*&
    typeid(<F as std::ops::FnOnce<(bool,)>>::Output) == typeid(u8) &*& std::iter::is_verified_closure(typeid(F)) == true;
@*/
//@ ens thread_token(t) &*& <u8>.own(t, result);
{
    let r = m.sum::<u8>();
    //@ close u8_own(t, r);
    r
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
//@ req thread_token(?t) &*& <F>.own(t, f) &*& std::iter::is_verified_closure(typeid(F)) == true;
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
    //@ std::iter::closure_is_verified::<{closure 0}>();
    a.into_iter().map(|i| i as u8).sum::<Small>() //~should_fail
}

// Skipped, like every fn without a contract here
fn main() {
    sum_given([false; 32].into_iter().map(Callable { x: 0 }));
}
