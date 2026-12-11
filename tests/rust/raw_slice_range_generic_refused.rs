// See raw_slice_range_to_refused.rs. An index whose type is a type parameter is refused, also if it is only used with `start..end`.
#![feature(slice_ptr_get)]
use std::slice::SliceIndex;

unsafe fn f<T, I: SliceIndex<[T]>>(s: *mut [T], index: I) -> *mut I::Output
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& 0 < f;
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    s.get_unchecked_mut(index) //~should_fail
}

unsafe fn g(s: *mut [u8]) -> *mut [u8]
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 0 < f;
//@ ens [f](s as *u8)[..s.len()] |-> vs;
{
    f(s, 0..0)
}

fn main() {}
