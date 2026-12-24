// The Ch30 specs for core's integer logarithm methods (std/lib.rsspec): ilog_pow and is_ilog, NonZero::new for the unsigned types,
// close_NonZero_<T>_own, NonZero::<T>::leading_zeros, intrinsics::ctlz_nonzero, and the contracts of checked_ilog10, ilog10, ilog2
// and checked_ilog2. Each must-fail line is refused for the reason in its comment.

#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::num::NonZero;

/*@

lem pow_values()
    req true;
    ens std::num::ilog_pow(10, 0) == 1 &*& std::num::ilog_pow(10, 38) == 100000000000000000000000000000000000000 &*&
        std::num::ilog_pow(2, 127) == 170141183460469231731687303715884105728 &*& std::num::ilog_pow(3, 5) == 243;
{
}

lem pow_wrong()
    req true;
    ens std::num::ilog_pow(10, 3) == 999; //~should_fail
{
}

lem ilog_intro_elim()
    req true;
    ens std::num::is_ilog(10, 999, 2) == true;
{
    std::num::is_ilog_intro(10, 999, 2);
}

lem ilog_intro_false()
    req true;
    ens true;
{
    std::num::is_ilog_intro(10, 1000, 2); //~should_fail
}

// ilog_pow(10, 258) is not 10^258 (the definition holds below 256), so is_ilog asks r < 255: 258 is no logarithm of 100.
lem ilog_intro_large()
    req true;
    ens true;
{
    std::num::is_ilog_intro(10, 100, 258); //~should_fail
}

lem ilog_elim_bound(n: i32)
    req std::num::is_ilog(2, n, 3) == true;
    ens 8 <= n &*& n < 16;
{
    std::num::is_ilog_elim(2, n, 3);
}

lem ilog_elim_wrong(n: i32)
    req std::num::is_ilog(2, n, 3) == true;
    ens n < 15; //~should_fail
{
    std::num::is_ilog_elim(2, n, 3);
}

@*/

unsafe fn new_u16(n: u16) -> bool
//@ req true;
//@ ens result == (n != 0);
{
    match NonZero::new(n) {
        Some(nz) => { nz.get() != 0 }
        None => false,
    }
}

unsafe fn new_u128_wrong(n: u128) -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    match NonZero::new(n) {
        Some(_) => true,
        None => false,
    }
}

unsafe fn lz_u8(n: NonZero<u8>) -> u32
//@ req true;
//@ ens result < 8;
{
    n.leading_zeros()
}

unsafe fn lz_u32_wrong(n: NonZero<u32>) -> u32
//@ req true;
//@ ens result < 31; //~should_fail
{
    n.leading_zeros()
}

unsafe fn ctlz_i32(x: i32) -> u32
//@ req 0 < x;
//@ ens result < 32;
{
    unsafe { std::intrinsics::ctlz_nonzero(x) }
}

unsafe fn ctlz_zero() -> u32
//@ req true;
//@ ens true;
{
    unsafe { std::intrinsics::ctlz_nonzero(0i64) } //~should_fail
}

unsafe fn checked_u8(n: u8) -> std::option::Option<u32>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& match result { Option::None => n == 0, Option::Some(r) => std::num::is_ilog(10, n, r) == true };
{
    let r = n.checked_ilog10();
    //@ leak <std::option::Option<u32>>.own(t, r);
    r
}

unsafe fn checked_i64_wrong(n: i64) -> std::option::Option<u32>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result != std::option::Option::None; //~should_fail
{
    let r = n.checked_ilog2();
    //@ leak <std::option::Option<u32>>.own(t, r);
    r
}

fn main() {}
