// verifast_options{skip_specless_fns}

// Fieldless enum variants (discriminant == index) are accepted as const generic arguments.
// core::intrinsics::AtomicOrdering: Relaxed = 0, Release = 1, Acquire = 2, AcqRel = 3, SeqCst = 4.
// (A spec that mentions the callee's own const parameter M needs const generic parameters in
// specified functions, verifast/verifast#1048; that the variants stay distinct is tested through
// the atomic intrinsic specs and in refinement_checker/const-generic-enum_verified_bad.rs.)

#![allow(internal_features)]
#![feature(core_intrinsics)]
#![feature(min_adt_const_params)]

use std::intrinsics::AtomicOrdering as AO;

fn takes_ordering<const M: AO>()
//@ req true;
//@ ens true;
{
}

fn caller()
//@ req true;
//@ ens true;
{
    takes_ordering::<{ AO::Relaxed }>();
    takes_ordering::<{ AO::Release }>();
    takes_ordering::<{ AO::Acquire }>();
    takes_ordering::<{ AO::AcqRel }>();
    takes_ordering::<{ AO::SeqCst }>();
}

fn main() {}
