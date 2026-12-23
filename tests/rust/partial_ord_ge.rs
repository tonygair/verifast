// The contracts of `PartialOrd::partial_cmp` and of the default method `PartialOrd::ge` (std/lib.rsspec, Ch28 H2): those of a
// safe function with these signatures. Each reference is shared for its lifetime; the lifetime tokens come back, after a return
// and after a panic. Nothing is said about the answer. An impl's own `partial_cmp`, or its own `ge`, is checked against them.
// `x >= y` stands for `PartialOrd::ge(&*x, &*y)`; the calls below are written in that form so that the lifetimes can be named.
// Paths after a panic are checked here.

use std::cmp::Ordering;

// A generic caller: `ge` on any T, with the two shares and two tokens.
unsafe fn ge_generic<'a, 'b, T: PartialOrd>(x: &'a T, y: &'b T) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_](<T>.share('b, t, y)) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    <T as PartialOrd>::ge/*@::<T, T, 'a, 'b>@*/(x, y)
}

// The same with `partial_cmp`: the result is owned (an Option<Ordering> owns nothing).
unsafe fn partial_cmp_generic<'a, 'b, T: PartialOrd>(x: &'a T, y: &'b T) -> Option<Ordering>
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_](<T>.share('b, t, y)) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <std::option::Option<std::cmp::Ordering>>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    <T as PartialOrd>::partial_cmp/*@::<T, T, 'a, 'b>@*/(x, y)
}

// core's body of the default `ge`, `self.partial_cmp(other).is_some_and(Ordering::is_ge)`, with `is_some_and` (`match self
// { None => false, Some(x) => f(x) }`, option.rs) and `is_ge` (`self.as_raw() >= 0`, cmp.rs: Less is -1) unfolded. It meets
// the contract of `ge` from that of `partial_cmp` alone.
unsafe fn ge_body_unfolded<'a, 'b, T: PartialOrd>(x: &'a T, y: &'b T) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_](<T>.share('b, t, y)) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    let o = <T as PartialOrd>::partial_cmp/*@::<T, T, 'a, 'b>@*/(x, y);
    //@ leak <std::option::Option<std::cmp::Ordering>>.own(t, o);
    match o {
        None => false,
        Some(c) => match c { Ordering::Less => false, _ => true },
    }
}

// Refused: nothing is known about the answer.
unsafe fn ge_says_nothing<'a, 'b, T: PartialOrd>(x: &'a T, y: &'b T) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_](<T>.share('b, t, y)) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& result == true; //~should_fail
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    <T as PartialOrd>::ge/*@::<T, T, 'a, 'b>@*/(x, y)
}

// Refused: `ge` needs the share of the second operand.
unsafe fn ge_without_share<'a, 'b, T: PartialOrd>(x: &'a T, y: &'b T) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    <T as PartialOrd>::ge/*@::<T, T, 'a, 'b>@*/(x, y) //~should_fail
}

// Refused: `ge` may panic, and a panic gives back only the thread and the tokens.
unsafe fn ge_never_panics<'a, 'b, T: PartialOrd>(x: &'a T, y: &'b T) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_](<T>.share('b, t, y)) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
//@ on_unwind_ens false; //~should_fail
{
    <T as PartialOrd>::ge/*@::<T, T, 'a, 'b>@*/(x, y)
}

// Refused: the token of 'b is not kept by `ge`.
unsafe fn ge_keeps_token<'a, 'b, T: PartialOrd>(x: &'a T, y: &'b T) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_](<T>.share('b, t, y)) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [2*qb]lifetime_token('b); //~should_fail
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    <T as PartialOrd>::ge/*@::<T, T, 'a, 'b>@*/(x, y)
}

// A type of this crate. Its own `partial_cmp` is checked against the trait's contract.
struct Always;

impl PartialEq for Always {
    fn eq<'a, 'b>(&'a self, other: &'b Always) -> bool
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<Always>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<Always>.share('b, t, other));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        true
    }
}

impl PartialOrd for Always {
    fn partial_cmp<'a, 'b>(&'a self, other: &'b Always) -> Option<Ordering>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<Always>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<Always>.share('b, t, other));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <std::option::Option<std::cmp::Ordering>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        //@ close std::cmp::Ordering_own(t, std::cmp::Ordering::Equal);
        //@ close std::option::Option_own::<std::cmp::Ordering>(t, std::option::Option::Some(std::cmp::Ordering::Equal));
        Some(Ordering::Equal)
    }
}

// The default `ge` on it, with distinct lifetimes for the two operands.
unsafe fn always_ge<'a, 'b>(x: &'a Always, y: &'b Always) -> bool
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<Always>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [?qb]lifetime_token('b) &*& [_](<Always>.share('b, t, y)) &*& [_]frac_borrow('b, ref_initialized_(y));
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
{
    <Always as PartialOrd>::ge/*@::<Always, Always, 'a, 'b>@*/(x, y)
}

// Refused: an impl's `partial_cmp` must give back the tokens, as the trait's contract says.
struct Greedy;

impl PartialEq for Greedy {
    fn eq<'a, 'b>(&'a self, other: &'b Greedy) -> bool
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<Greedy>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<Greedy>.share('b, t, other));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        true
    }
}

impl PartialOrd for Greedy {
    // (VeriFast reports the mismatch with the trait's contract at the header.)
    fn partial_cmp<'a, 'b>(&'a self, other: &'b Greedy) -> Option<Ordering> //~should_fail
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<Greedy>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<Greedy>.share('b, t, other));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& <std::option::Option<std::cmp::Ordering>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        //@ leak [qb]lifetime_token('b);
        //@ close std::cmp::Ordering_own(t, std::cmp::Ordering::Less);
        //@ close std::option::Option_own::<std::cmp::Ordering>(t, std::option::Option::Some(std::cmp::Ordering::Less));
        Some(Ordering::Less)
    }
}

// Refused: an impl that overrides `ge` is checked against the trait's contract (here it would keep half of the token of 'a).
struct OwnGe;

impl PartialEq for OwnGe {
    fn eq<'a, 'b>(&'a self, other: &'b OwnGe) -> bool
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<OwnGe>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<OwnGe>.share('b, t, other));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        true
    }
}

impl PartialOrd for OwnGe {
    fn partial_cmp<'a, 'b>(&'a self, other: &'b OwnGe) -> Option<Ordering>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<OwnGe>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<OwnGe>.share('b, t, other));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <std::option::Option<std::cmp::Ordering>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        //@ close std::option::Option_own::<std::cmp::Ordering>(t, std::option::Option::None);
        None
    }

    // (VeriFast reports the mismatch with the trait's contract at the header.)
    fn ge<'a, 'b>(&'a self, other: &'b OwnGe) -> bool //~should_fail
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<OwnGe>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<OwnGe>.share('b, t, other));
    //@ ens thread_token(t) &*& [qa/2]lifetime_token('a) &*& [qb]lifetime_token('b);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
    {
        //@ leak [qa/2]lifetime_token('a);
        false
    }
}

fn main() {}
