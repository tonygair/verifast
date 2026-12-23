// A verified closure whose signature mentions a lifetime, passed to a function of this crate (2026-12-23).
//
// Before, only a std function could take such a closure: a callee whose body VeriFast verifies chooses, in the ghost generic
// arguments of its `call_mut`, the lifetime of the reference it passes, and could choose one that it has ended (the `[_]share`
// stays). Now a function of this crate can take it, for a type parameter P that it only calls and hands to no other fn (the exporter
// checks this: fnCalledTypeParams), and each of its calls `<P as Fn*<A>>::call*` holds the lifetimes in P and A for the call. The
// caller holds the lifetimes of the closure's type and signature, as for a std callee.

#![feature(unboxed_closures, fn_traits)]

// Calls p only, with the lifetime 'a, which it holds.
unsafe fn call_with<'a, P: FnMut(&'a u8) -> bool>(x: &'a u8, mut p: P) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]u8_share('a, t, x) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& <P>.own(t, p);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_ref_own::<'a, u8>(x);
    //@ close_tuple_1_own::<&'a u8>(t, std_tuple_1_::<&'a u8> { 0: x });
    let b = p/*@::<P, (&'a u8,), 'static>@*/(x);
    //@ leak <bool>.own(t, b);
    b
}

// The caller passes a closure that captures `&mut u64` and takes `&'a u8`.
unsafe fn caller<'a>(x: &'a u8, n: &mut u64) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]u8_share('a, t, x) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& *n |-> ?n0;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *n |-> _;
{
    //@ let k = begin_lifetime();
    let r;
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'k mut u64> { 0: n });
        r = call_with/*@::<'a, std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>@*/(x, |_y| {
            //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
            //@ open u64_full_borrow_content(_t, c.0)();
            *n = 1;
            //@ close u64_full_borrow_content(_t, c.0)();
            //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
            //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ close <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, c);
            true
        });
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, u64_full_borrow_content(t, n));
    //@ open u64_full_borrow_content(t, n)();
    r
}

fn main() {}
