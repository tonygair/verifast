// Run with -skip_specless_fns. std's unsafe trait Allocator has contracts in std/lib.rsspec, and generic code relies on them. Checking
// an impl against them is not yet supported, so an impl fn that is verified is refused; it must not be left unchecked. This one
// asks for `false`, which the contract of Allocator::deallocate does not give.
#![feature(allocator_api)]
use std::alloc::{AllocError, Allocator, Layout};
use std::ptr::NonNull;

pub struct Bad;

unsafe impl Allocator for Bad { //~should_fail
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> { Err(AllocError) }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout)
    //@ req false;
    //@ ens true;
    { }
}

fn main() {}
