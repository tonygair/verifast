// verifast_options{ignore_unwind_paths}

// Ch10 (String::from_utf16_units(units: impl Iterator<Item = u16>, ..)): the type parameter that rustc makes for an `impl Trait` argument is
// called `Impl$<index>` in VeriFast, so a contract can name it. Before, VeriFast refused the fn: "Type parameters must start with an
// uppercase letter". `$` cannot occur in a Rust identifier, so the name is never that of another parameter.

#![allow(dead_code)]

unsafe fn count(units: impl Iterator<Item = u16>, n: usize) -> usize
//@ req thread_token(?t) &*& <Impl$0>.own(t, units);
//@ ens thread_token(t) &*& result == n;
{
    std::mem::drop(units);
    n
}

// The index is the parameter's own: here the impl Trait parameter comes after T.
unsafe fn second<T>(x: T, units: impl Iterator<Item = u16>) -> T
//@ req thread_token(?t) &*& <Impl$1>.own(t, units);
//@ ens thread_token(t) &*& result == x;
{
    std::mem::drop(units);
    x
}

// ---- Should fail ----

unsafe fn wrong_claim(units: impl Iterator<Item = u16>, n: usize) -> usize
//@ req thread_token(?t) &*& <Impl$0>.own(t, units);
//@ ens thread_token(t) &*& result == n + 1; //~should_fail
{
    std::mem::drop(units);
    n
}

// The name stands for the parameter's type, not another: an own of the parameter is not an own of T.
unsafe fn not_t<T>(x: T, units: impl Iterator<Item = u16>) -> T
//@ req thread_token(?t) &*& <Impl$1>.own(t, units);
//@ ens thread_token(t) &*& <T>.own(t, x); //~should_fail
{
    std::mem::drop(units);
    x
}

fn main() {}
