// reborrow-req attack (2026-12-24), a3: as a1, for a generic cell struct; the size comes from the precondition, which a caller with
// T = [u8; 4] meets. The reborrow must be refused.
use std::cell::UnsafeCell;
pub struct S<T> { c: UnsafeCell<T> }

unsafe fn a3<T>(s: &[u8]) -> usize
//@ req is_valid_ref_address(s as *u8 as *S<T>) == true &*& s.len() <= std::mem::size_of::<S<T>>();
//@ ens true;
{
    //@ close_ref_initialized_S::<T>(s as *u8 as *S<T>, 1/2);
    let t: &[u8] = &*s; //~should_fail
    //@ leak [_]ref_initialized(_);
    t.len()
}

fn main() {}
