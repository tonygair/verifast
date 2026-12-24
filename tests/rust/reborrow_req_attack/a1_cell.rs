// reborrow-req attack (2026-12-24), a1: ref_initialized::<S> of an all-UnsafeCell struct is made from nothing (close_ref_initialized_S
// asks only for the address, G258), so it is no evidence that the bytes of the slice are there. The reborrow must be refused.
use std::cell::UnsafeCell;
pub struct S { c: UnsafeCell<u8> }

unsafe fn a1(s: &[u8]) -> usize
//@ req s.len() == 1 &*& is_valid_ref_address(s as *u8 as *S) == true &*& std::mem::size_of::<S>() == 1;
//@ ens true;
{
    //@ close_ref_initialized_S(s as *u8 as *S, 1/2);
    let t: &[u8] = &*s; //~should_fail
    //@ leak [_]ref_initialized(_);
    t.len()
}

// a1b: the same, without the size assumption.
unsafe fn a1b(s: &[u8]) -> usize
//@ req s.len() == 1 &*& is_valid_ref_address(s as *u8 as *S) == true;
//@ ens true;
{
    //@ close_ref_initialized_S(s as *u8 as *S, 1/2);
    let t: &[u8] = &*s; //~should_fail
    //@ leak [_]ref_initialized(_);
    t.len()
}

// a5: a slice of such elements; slice_ref_initialized::<S> closed from nothing.
unsafe fn a5(s: &[S]) -> usize
//@ req s.len() == 1 &*& is_valid_ref_address(s as *S) == true;
//@ ens true;
{
    //@ close_ref_initialized_S(s as *S, 1/2);
    //@ close slice_ref_initialized::<S>(s as *S + 1, 0);
    //@ close [1/2]slice_ref_initialized::<S>(s as *S, 1);
    let t: &[S] = &*s; //~should_fail
    //@ leak [_]slice_ref_initialized::<S>(_, _);
    t.len()
}

fn main() {}
