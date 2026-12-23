// Ch7 (DRAFT, 2026-12-23). Must be refused: with //~atomic_place_ref, the reference still needs a place (memory, or a part of an atomic permission put
// aside). Here there is neither, so the memory may be gone.
#![allow(dead_code)]
use std::cell::UnsafeCell;

pub struct S { c: UnsafeCell<u16> }
//@ pred <S>.own(t, s) = true;

unsafe fn marker_nothing(p: *const S)
//@ req ref_precreated_token(p, ?r) &*& ref_initialized(r);
//@ ens ref_initialized(r);
{
    let _r: &S = &*p; //~atomic_place_ref
}

fn main() {}
