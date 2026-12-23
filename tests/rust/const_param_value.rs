// A const parameter N of an integer type, used as a value in a body, is int_of_const(typeid(N)).

unsafe fn value<const N: usize>() -> usize
//@ req true;
//@ ens result == int_of_const(typeid(N));
//@ on_unwind_ens false;
{
    N
}

unsafe fn compare<const N: usize>(len: usize) -> bool
//@ req true;
//@ ens result == (len < int_of_const(typeid(N)));
//@ on_unwind_ens false;
{
    len < N
}

// The limits are those of N's type.
unsafe fn half<const N: u8>() -> u8
//@ req true;
//@ ens 0 <= result &*& result <= 127;
//@ on_unwind_ens false;
{
    //@ div_rem_nonneg(int_of_const(typeid(N)), 2);
    N / 2
}

unsafe fn signed<const N: i8>() -> i8
//@ req true;
//@ ens result == int_of_const(typeid(N));
//@ on_unwind_ens false;
{
    N
}

unsafe fn wide<const N: i128, const M: u128>(first: bool) -> bool
//@ req true;
//@ ens result == if first { int_of_const(typeid(N)) < 0 } else { int_of_const(typeid(M)) == 0 };
//@ on_unwind_ens false;
{
    if first { N < 0 } else { M == 0 }
}

struct S<const N: usize>;

impl<const N: usize> S<N> {
    unsafe fn both<const M: usize>() -> bool
    //@ req true;
    //@ ens result == (int_of_const(typeid(N)) == int_of_const(typeid(M)));
    //@ on_unwind_ens false;
    {
        N == M
    }

    unsafe fn pass_on<const M: usize>() -> usize
    //@ req true;
    //@ ens result == int_of_const(typeid(M));
    //@ on_unwind_ens false;
    {
        value::<M>()
    }
}

unsafe fn callers()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let a = value::<3>();
    //@ assert a == 3;
    let b = signed::<-128>();
    //@ assert b == -128;
    let c = S::<5>::both::<5>();
    //@ assert c;
    let d = S::<5>::both::<6>();
    //@ assert !d;
    let e = S::<5>::pass_on::<6>();
    //@ assert e == 6;
    let f = value::<18446744073709551615>();
    //@ assert f == 18446744073709551615;
}

// ---- Refused

unsafe fn two_params_equal<const N: usize, const M: usize>() -> usize
//@ req true;
//@ ens result == int_of_const(typeid(M)); //~should_fail
//@ on_unwind_ens false;
{
    N
}

unsafe fn impl_and_fn_param<const N: usize>() -> bool
//@ req true;
//@ ens result == true; //~should_fail
//@ on_unwind_ens false;
{
    S::<N>::both::<4>()
}

unsafe fn may_be_zero<const N: usize>() -> usize
//@ req true;
//@ ens 1 <= result; //~should_fail
//@ on_unwind_ens false;
{
    N
}

unsafe fn may_be_negative<const N: i32>() -> i32
//@ req true;
//@ ens 0 <= result; //~should_fail
//@ on_unwind_ens false;
{
    N
}

unsafe fn may_be_max<const N: usize>() -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    N + 1 //~should_fail
}

unsafe fn may_be_min<const N: i32>() -> i32
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    -N //~should_fail
}

unsafe fn division<const N: usize>(x: usize) -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false; //~should_fail
{
    x / N // Panics if N is 0
}

unsafe fn to_smaller_type<const N: u16>() -> u8
//@ req true;
//@ ens result == int_of_const(typeid(N)); //~should_fail
//@ on_unwind_ens false;
{
    N as u8
}

unsafe fn out_of_bounds<const N: usize>(p: *const u8) -> u8
//@ req [?f]p[..int_of_const(typeid(N))] |-> ?bs;
//@ ens [f]p[..int_of_const(typeid(N))] |-> bs;
//@ on_unwind_ens false;
{
    *p.add(N) //~should_fail
}

// A closure inside a generic function is verified since 2026-12-23 (closure_capture/), with N in its type, but its ownership is not
// closed here, so the call is refused (see closure_args.rs).
unsafe fn in_closure<'a, const N: u64>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    it.fold(0, |acc, _x| acc | N) //~should_fail
}

// The body is not contradictory.
unsafe fn not_contradictory<const N: usize, const M: i8>() -> bool
//@ req true;
//@ ens false; //~should_fail
//@ on_unwind_ens false;
{
    N == 0 && M == 0
}
