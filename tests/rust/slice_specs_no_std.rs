// The specs of get_unchecked and get_unchecked_mut on raw slices, [T]::get_unchecked(..n) and [MaybeUninit<T>]::assume_init_ref are also found
// in a no_std crate, where rustc writes the paths with `core`. See also raw_slice_get_unchecked.rs, slice_get_unchecked_range_to.rs and
// slice_assume_init_ref.rs.

#![no_std]
#![crate_type = "lib"]
#![allow(dead_code)]
#![feature(slice_ptr_get)]

use core::mem::MaybeUninit;

//@ use std::mem::MaybeUninit;

unsafe fn raw<T>(s: *const [T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i;
{
    unsafe { s.get_unchecked(i) }
}

unsafe fn raw_bad<T>(s: *const [T], i: usize) -> *const T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& i <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked(i) } //~should_fail
}

unsafe fn raw_mut<T>(s: *mut [T], i: usize) -> *mut T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& i < s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result == s as *T + i;
{
    unsafe { s.get_unchecked_mut(i) }
}

unsafe fn raw_mut_bad<T>(s: *mut [T], i: usize) -> *mut T
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& i <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked_mut(i) } //~should_fail
}

unsafe fn range_to<T>(s: &[T], n: usize) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs &*& n <= s.len();
//@ ens [f](s as *T)[..s.len()] |-> vs &*& result as *T == s as *T &*& result.len() == n;
{
    unsafe { s.get_unchecked(..n) as *const [T] }
}

unsafe fn range_to_bad<T>(s: &[T], n: usize) -> *const [T]
//@ req [?f](s as *T)[..s.len()] |-> ?vs;
//@ ens [f](s as *T)[..s.len()] |-> vs;
{
    unsafe { s.get_unchecked(..n) as *const [T] } //~should_fail
}

unsafe fn init<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req [?f](s as *MaybeUninit<T>)[..s.len()] |-> ?ms &*& forall(ms, std::mem::MaybeUninit_is_init) == true;
//@ ens [f](s as *MaybeUninit<T>)[..s.len()] |-> ms &*& result as *T == s as *T &*& result.len() == s.len();
{
    unsafe { s.assume_init_ref() as *const [T] }
}

unsafe fn init_bad<T>(s: &[MaybeUninit<T>]) -> *const [T]
//@ req [?f](s as *MaybeUninit<T>)[..s.len()] |-> ?ms;
//@ ens [f](s as *MaybeUninit<T>)[..s.len()] |-> ms;
{
    unsafe { s.assume_init_ref() as *const [T] } //~should_fail
}
