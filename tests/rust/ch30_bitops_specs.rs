// The Ch30 facts: the one-step lemmas about `>>`, `&` and `^` (prelude_core.rsspec), NonZero_<uN>_limits, `cast_unsigned` and
// NonZero::<u64>::new_unchecked (std/lib.rsspec). Each must-fail line is refused for the reason in its comment.

use std::num::NonZero;

/*@

lem two_steps_and(x: i32, y: i32)
    req 0 <= x &*& x < 4 &*& 0 <= y &*& y < 4;
    ens bitand_uintN(x, y, 2) == 2 * ((x / 2) % 2) * ((y / 2) % 2) + (x % 2) * (y % 2);
{
    bitand_uintN_step(x, y, 2);
    div_rem_nonneg(x, 2); div_rem_nonneg(y, 2);
    bitand_uintN_step(x / 2, y / 2, 1);
    div_rem_nonneg(x / 2, 2); div_rem_nonneg(y / 2, 2);
    if x / 2 / 2 >= 1 { assert false; }
    if y / 2 / 2 >= 1 { assert false; }
    bitand_uintN_zero(x / 2 / 2, y / 2 / 2);
}

lem and_values()
    req true;
    ens bitand_uintN(3, 1, 2) == 1 &*& bitand_uintN(2, 1, 2) == 0 &*& bitand_uintN(3, 2, 2) == 2;
{
    two_steps_and(3, 1); two_steps_and(2, 1); two_steps_and(3, 2);
}

lem xor_values()
    req true;
    ens bitxor_uintN(3, 1, 1) == 0 &*& bitxor_uintN(2, 1, 1) == 1;
{
    bitxor_uintN_step(3, 1, 1); bitxor_uintN_zero(1, 0);
    bitxor_uintN_step(2, 1, 1); bitxor_uintN_zero(1, 0);
}

lem shift_values()
    req true;
    ens (5 >> 1) == 2 &*& (5 >> 0) == 5;
{
    shiftright_step(5, 1); shiftright_zero(2); shiftright_zero(5);
}

// Only for x >= 0: a negative x is refused.
lem shift_negative()
    req true;
    ens true;
{
    shiftright_step(-1, 1); //~should_fail
}

// Only with at least one bit.
lem and_no_bits()
    req true;
    ens true;
{
    bitand_uintN_step(1, 1, 0); //~should_fail
}

// The lemmas do not give a false value.
lem and_false()
    req true;
    ens true;
{
    and_values();
    assert bitand_uintN(3, 1, 2) == 0; //~should_fail
}

lem xor_false()
    req true;
    ens true;
{
    xor_values();
    assert bitxor_uintN(3, 1, 1) == 1; //~should_fail
}

@*/

unsafe fn nonzero_u8(nz: NonZero<u8>) -> u8
//@ req true;
//@ ens 0 < result;
{
    //@ std::num::NonZero_u8_limits(nz);
    nz.get()
}

unsafe fn nonzero_u128_bound(nz: NonZero<u128>) -> u128
//@ req true;
//@ ens 0 < result && result <= 340282366920938463463374607431768211455;
{
    //@ std::num::NonZero_u128_limits(nz);
    nz.get()
}

unsafe fn nonzero_u16_not_zero_claim(nz: NonZero<u16>) -> u16
//@ req true;
//@ ens result == 0; //~should_fail
{
    //@ std::num::NonZero_u16_limits(nz);
    nz.get()
}

unsafe fn cast_negative() -> u8
//@ req true;
//@ ens result == 255;
{
    (-1i8).cast_unsigned()
}

unsafe fn cast_positive(x: i64) -> u64
//@ req 0 <= x;
//@ ens result == x;
{
    x.cast_unsigned()
}

unsafe fn cast_wrong() -> u32
//@ req true;
//@ ens result == 1; //~should_fail
{
    (-1i32).cast_unsigned()
}

unsafe fn new_unchecked_ok(n: u64) -> u64
//@ req n == 7;
//@ ens result == 7;
{
    let nz = unsafe { NonZero::<u64>::new_unchecked(n) };
    //@ leak <std::num::NonZero<u64>>.own(_, nz);
    nz.get()
}

unsafe fn new_unchecked_zero() -> u64
//@ req true;
//@ ens true;
{
    let nz = unsafe { NonZero::<u64>::new_unchecked(0) }; //~should_fail
    nz.get()
}

fn main() {}
