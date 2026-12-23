// ch16 A and B: what the contract of `NonZero::<usize>::new_unchecked`, and VeriFast's check of `core::intrinsics::unchecked_add`
// (the MIR operator AddUnchecked), refuse.
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::num::NonZero;

// The addition may overflow.
unsafe fn add_may_overflow(x: usize) -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { std::intrinsics::unchecked_add(x, 1) } //~should_fail
}

// It overflows by one.
unsafe fn add_overflows_by_one(x: usize) -> usize
//@ req x == usize::MAX;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { std::intrinsics::unchecked_add(x, 1) } //~should_fail
}

// original_step without its type invariant: step_minus_one may be usize::MAX.
unsafe fn original_step_no_invariant(step_minus_one: usize) -> NonZero<usize>
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { NonZero::new_unchecked(std::intrinsics::unchecked_add(step_minus_one, 1)) } //~should_fail
}

// A wrong result.
unsafe fn add_wrong(x: usize, y: usize) -> usize
//@ req x + y <= usize::MAX;
//@ ens result == x + y + 1; //~should_fail
//@ on_unwind_ens false;
{
    unsafe { std::intrinsics::unchecked_add(x, y) }
}

// For a u8 too, the sum may not pass u8::MAX.
unsafe fn add_u8(x: u8, y: u8) -> u8
//@ req x + y <= 256;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { std::intrinsics::unchecked_add(x, y) } //~should_fail
}

// Zero.
unsafe fn nonzero_of_zero() -> NonZero<usize>
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { NonZero::new_unchecked(0) } //~should_fail
}

// A value that may be zero.
unsafe fn nonzero_of_any(n: usize) -> NonZero<usize>
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { NonZero::new_unchecked(n) } //~should_fail
}

// A wrong value.
unsafe fn nonzero_wrong(n: usize) -> NonZero<usize>
//@ req n != 0;
//@ ens result.get() != n; //~should_fail
//@ on_unwind_ens false;
{
    unsafe { NonZero::new_unchecked(n) }
}

// Only for usize.
unsafe fn nonzero_u8(n: u8) -> NonZero<u8>
//@ req n != 0;
//@ ens true;
//@ on_unwind_ens false;
{
    unsafe { NonZero::new_unchecked(n) } //~should_fail
}

// Neither unwinds.
unsafe fn claims_unwind(n: usize) -> usize
//@ req n != 0 &*& n < usize::MAX;
//@ ens false; //~should_fail
//@ on_unwind_ens true;
{
    let nz = unsafe { NonZero::new_unchecked(std::intrinsics::unchecked_add(n, 1)) };
    nz.get()
}

fn main() {}
