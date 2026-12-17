// Run with -skip_specless_fns. These impls have no specs, so they are skipped. VeriFast must list by name, on one line, those for which
// generic code relies on a promise that nobody checked; testsuite.mysh greps for exactly that line. The impls break the promises.
#![feature(allocator_api)]
use std::alloc::{AllocError, Allocator, Layout};
use std::ptr::NonNull;

pub struct S { x: u8 }
pub enum E {}

pub unsafe trait UnsafeTrait {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10;

    fn also_small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10;
    { Self::small() }
}

// Listed: a required fn, and an override of a default method.
unsafe impl UnsafeTrait for S {
    fn small() -> usize { 10 }
    fn also_small() -> usize { 10 }
}

// Listed: an enum. `also_small` is the verified default body, so it is not skipped.
unsafe impl UnsafeTrait for E {
    fn small() -> usize { 10 }
}

pub trait SafeTrait {
    fn plain() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread);

    unsafe fn one() -> usize;
    //@ req true;
    //@ ens result == 1;
}

// Listed: `one`, an unsafe fn. Not listed: `plain`, whose contract follows from its type.
impl SafeTrait for S {
    fn plain() -> usize { 10 }
    unsafe fn one() -> usize { 0 }
}

// Listed: an unsafe trait of another crate, with contracts in std/lib.rsspec.
unsafe impl Allocator for S {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> { Err(AllocError) }
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) { }
}

fn main() {}
