// f16, f32 and f64 values (Ch28 F1): passed, returned, stored, read through a shared reference, as constants. Their values are opaque,
// and every float operation is refused (see float_op_*.rs). The impls of a crate trait for the float types are checked against the
// trait's specs, with std's to_bits and classify (bin/rust/std/lib.rsspec).
// verifast_options{skip_specless_fns}
#![feature(f16)]
#![allow(dead_code)]
use std::num::FpCategory;

fn id32(x: f32) -> f32 { x }
fn id64(x: f64) -> f64 { x }
fn id16(x: f16) -> f16 { x }
fn min32() -> f32 { f32::MIN_POSITIVE }
fn min64() -> f64 { f64::MIN_POSITIVE }
fn min16() -> f16 { f16::MIN_POSITIVE }
fn lit() -> f64 { 1.5 }
fn through_ref(x: &f64) -> f64 { *x }
fn through_ref32(x: &f32) -> f32 { *x }

fn in_memory(x: f32) -> f32 {
    let mut a = [x; 2];
    a[1] = x;
    a[0]
}

struct S { a: f32, b: f16 }

unsafe fn mk(a: f32, b: f16) -> S
//@ req true;
//@ ens result.a == a &*& result.b == b;
{
    S { a, b }
}

// The same constant twice is the same value (its bits); nothing else is known of it.
fn same_const() -> bool
//@ req true;
//@ ens true;
{
    let a = f32::MIN_POSITIVE;
    let b = f32::MIN_POSITIVE;
    //@ assert a == b;
    true
}

fn distinct_consts() -> bool
//@ req true;
//@ ens true;
{
    let a = f64::MIN_POSITIVE;
    let b = f64::MAX;
    //@ assert a != b; //~should_fail
    true
}

// A read gives the value in memory; nothing else is known of it.
unsafe fn read_value(x: *const f64) -> f64
//@ req [?q](*x |-> ?v);
//@ ens [q](*x |-> v) &*& result == v;
{
    *x
}

fn to_bits_nothing(x: f32) -> u32
//@ req true;
//@ ens true;
{
    let b = x.to_bits();
    //@ assert b == 0; //~should_fail
    b
}

fn classify_nothing(x: f64) -> bool
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let c = x.classify();
    //@ leak <std::num::FpCategory>.own(t, c);
    //@ assert c == std::num::FpCategory::Normal; //~should_fail
    true
}

pub trait Float: Sized + Copy {
    type Int;

    fn classify(self) -> FpCategory;
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);

    fn to_bits(self) -> Self::Int;
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self);
    //@ ens thread_token(t) &*& < <Self as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);

    fn min_pos() -> Self;
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <Self>.own(t, result);
    //@ on_unwind_ens thread_token(t);
}

impl Float for f32 {
    type Int = u32;

    fn to_bits(self) -> Self::Int
    //@ req thread_token(?t) &*& t == currentThread &*& <f32>.own(t, self);
    //@ ens thread_token(t) &*& < <f32 as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.to_bits()
    }

    fn classify(self) -> FpCategory
    //@ req thread_token(?t) &*& t == currentThread &*& <f32>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.classify()
    }

    fn min_pos() -> Self
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <f32>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        f32::MIN_POSITIVE
    }
}

impl Float for f64 {
    type Int = u64;

    fn to_bits(self) -> Self::Int
    //@ req thread_token(?t) &*& t == currentThread &*& <f64>.own(t, self);
    //@ ens thread_token(t) &*& < <f64 as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.to_bits()
    }

    fn classify(self) -> FpCategory
    //@ req thread_token(?t) &*& t == currentThread &*& <f64>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.classify()
    }

    fn min_pos() -> Self
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <f64>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        f64::MIN_POSITIVE
    }
}

impl Float for f16 {
    type Int = u16;

    fn to_bits(self) -> Self::Int
    //@ req thread_token(?t) &*& t == currentThread &*& <f16>.own(t, self);
    //@ ens thread_token(t) &*& < <f16 as Float>::Int>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.to_bits()
    }

    fn classify(self) -> FpCategory
    //@ req thread_token(?t) &*& t == currentThread &*& <f16>.own(t, self);
    //@ ens thread_token(t) &*& <std::num::FpCategory>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        self.classify()
    }

    fn min_pos() -> Self
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& <f16>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        f16::MIN_POSITIVE
    }
}

// f16, f32 and f64 are different types, so <f64 as Float>::Int is u64, not u32.
fn int_types() -> bool
//@ req true;
//@ ens true;
{
    //@ assert typeid(<f32 as Float>::Int) == typeid(u32);
    //@ assert typeid(<f16 as Float>::Int) == typeid(u16);
    //@ assert typeid(<f64 as Float>::Int) == typeid(u32); //~should_fail
    true
}

// A float type is not an integer type.
fn not_int() -> bool
//@ req true;
//@ ens true;
{
    //@ assert typeid(f32) == typeid(u32); //~should_fail
    true
}

fn f16_not_u16() -> bool
//@ req true;
//@ ens true;
{
    //@ assert typeid(f16) == typeid(u16); //~should_fail
    true
}

fn main() {}
