// Must-fail cases for passing a closure whose signature mentions a lifetime to a function of this crate (see local_callee.rs).

#![feature(unboxed_closures, fn_traits)]

unsafe fn inner<'a, P: FnMut(&'a u8) -> bool>(x: &'a u8, mut p: P) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]u8_share('a, t, x) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& <P>.own(t, p);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_ref_own::<'a, u8>(x);
    //@ close_tuple_1_own::<&'a u8>(t, std_tuple_1_::<&'a u8> { 0: x });
    let b = p/*@::<P, (&'a u8,), 'static>@*/(x);
    //@ leak <bool>.own(t, b);
    b
}

// Hands p on to another fn: P is not one that it only calls, so a closure with signature lifetimes may not be passed to it.
unsafe fn hands_on<'a, P: FnMut(&'a u8) -> bool>(x: &'a u8, p: P) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]u8_share('a, t, x) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& <P>.own(t, p);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    inner(x, p)
}

// Not verified (assume_correct): may not be given such a closure either.
unsafe fn assumed<'a, P: FnMut(&'a u8) -> bool>(x: &'a u8, mut p: P) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, p);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ assume_correct
{
    p(x)
}

// UNSOUND if accepted: calls p with a reference of a lifetime 'b that it does not hold (it has no part of its token), so 'b could
// have ended. The call must hold the lifetimes in its generic arguments.
unsafe fn calls_dead<'b, P: FnMut(&'b u8) -> bool>(x: &'b u8, mut p: P) -> bool
//@ req thread_token(?t) &*& [_]u8_share('b, t, x) &*& <P>.own(t, p);
//@ ens thread_token(t);
{
    //@ close_ref_own::<'b, u8>(x);
    //@ close_tuple_1_own::<&'b u8>(t, std_tuple_1_::<&'b u8> { 0: x });
    let b = p/*@::<P, (&'b u8,), 'static>@*/(x); //~should_fail
    //@ leak <bool>.own(t, b);
    b
}

unsafe fn caller_hands_on<'a>(x: &'a u8, n: &u64) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]u8_share('a, t, x) &*& [_]frac_borrow('a, ref_initialized_(x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    hands_on(x, |_y| true) //~should_fail
}

unsafe fn caller_assumed<'a>(x: &'a u8) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]u8_share('a, t, x) &*& [_]frac_borrow('a, ref_initialized_(x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    assumed(x, |_y| true) //~should_fail
}

fn main() {}
