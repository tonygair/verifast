// ch16 A: the trusted contract of `NonZero::<usize>::new_unchecked`, used as in StepBy::original_step
// (library/core/src/iter/adapters/step_by.rs). B: `core::intrinsics::unchecked_add` needs no contract: the MIR that VeriFast
// reads has it as the operator AddUnchecked (rustc lowers the intrinsic), which VeriFast checks for overflow.
#![feature(core_intrinsics)]
#![allow(internal_features)]

use std::num::NonZero;

// original_step's body, with its type invariant as the precondition.
unsafe fn original_step(step_minus_one: usize) -> NonZero<usize>
//@ req step_minus_one < usize::MAX;
//@ ens result.get() == step_minus_one + 1;
//@ on_unwind_ens false;
{
    unsafe { NonZero::new_unchecked(std::intrinsics::unchecked_add(step_minus_one, 1)) }
}

unsafe fn add_exact(x: usize, y: usize) -> usize
//@ req x + y <= usize::MAX;
//@ ens result == x + y;
//@ on_unwind_ens false;
{
    unsafe { std::intrinsics::unchecked_add(x, y) }
}

// The bound is inclusive: the sum may be usize::MAX.
unsafe fn add_to_max(x: usize) -> usize
//@ req true;
//@ ens result == usize::MAX;
//@ on_unwind_ens false;
{
    unsafe { std::intrinsics::unchecked_add(usize::MAX - x, x) }
}

unsafe fn nonzero_of(n: usize) -> usize
//@ req n != 0;
//@ ens result == n;
//@ on_unwind_ens false;
{
    let nz = unsafe { NonZero::new_unchecked(n) };
    nz.get()
}

// A NonZero made this way is a valid NonZero<usize> (its own), as one from `NonZero::new`.
fn step_of(step_minus_one: usize) -> NonZero<usize>
{
    if step_minus_one == usize::MAX { panic!() }
    let r = unsafe { original_step(step_minus_one) };
    //@ std::num::close_NonZero_usize_own(_t, r);
    r
}

fn main() {
    let s = unsafe { original_step(1) };
    assert!(s.get() == 2);
    let m = unsafe { nonzero_of(usize::MAX) };
    assert!(m == usize::MAX);
}
