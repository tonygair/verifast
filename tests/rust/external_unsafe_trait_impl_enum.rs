// Run with -skip_specless_fns. As external_unsafe_trait_impl.rs, for an enum, with the trait named through `core` and renamed.
#![no_std]
#![feature(allocator_api)]
use core::alloc::{AllocError, Allocator as A, Layout};
use core::ptr::NonNull;

pub enum Bad { X }

unsafe impl A for Bad { //~should_fail
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> { Err(AllocError) }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout)
    //@ req false;
    //@ ens true;
    { }
}
