// Ch28 D1: `>>`, `<<`, `&` and `|` on a generic type go through the contracts of std::ops::{Shr, Shl, BitAnd, BitOr}
// (bin/rust/std/lib.rsspec): the contract of a safe fn of each signature. Nothing is known of a result, but that it is owned.
// verifast_options{skip_specless_fns}
#![allow(dead_code)]
use std::ops;

pub fn mix<I>(a: I, b: I, c: I, n: u32, m: u32) -> I
where
    I: ops::Shr<u32, Output = I> + ops::Shl<u32, Output = I> + ops::BitAnd<Output = I> + ops::BitOr<Output = I>,
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, a) &*& <I>.own(t, b) &*& <I>.own(t, c);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close u32_own(t, n);
    let x = a >> n;
    //@ close u32_own(t, m);
    let y = x << m;
    let z = y & b;
    z | c
}

// No claim about a result.
pub fn shr_nothing<I: ops::Shr<u32, Output = I>>(a: I, n: u32) -> I
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, a);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close u32_own(t, n);
    let r = a >> n;
    //@ assert r == a; //~should_fail
    r
}

// Each operand is given up: without its ownership, `b` cannot be passed again.
pub fn and_twice<I: ops::BitAnd<Output = I> + Copy>(a: I, b: I) -> I
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, a) &*& <I>.own(t, b);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    let x = a & b;
    x & b //~should_fail
}

// A shift amount needs its ownership too (here u32's, which is true, but must be shown).
pub fn shl_unowned<I: ops::Shl<u32, Output = I>>(a: I, n: u32) -> I
//@ req thread_token(?t) &*& t == currentThread &*& <I>.own(t, a);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    a << n //~should_fail
}

fn main() {}
