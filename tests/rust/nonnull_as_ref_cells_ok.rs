// NonNull::as_ref is refused for a type that is or has an UnsafeCell (see nonnull_as_ref_cells.rs). `&*p.as_ptr()` does the same, and asks for the memory.
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::ptr::NonNull;
pub struct S { v: UnsafeCell<u32> }
//@ pred <S>.own(t, s) = true;
pub struct Ptr { p: *const UnsafeCell<u32> }
//@ pred <Ptr>.own(t, s) = true;

unsafe fn cell_struct(n: NonNull<S>)
//@ req ref_precreated_token(n.as_ptr(), ?r) &*& ref_initialized(r) &*& [1/3](*n.as_ptr() |-> ?s);
//@ ens ref_initialized(r) &*& [1/3](*n.as_ptr() |-> s);
{
    let _r: &S = &*n.as_ptr();
}

// No UnsafeCell in its own memory, so as_ref is fine.
unsafe fn only_a_pointer(n: NonNull<Ptr>)
//@ req ref_precreated_token::<Ptr>(n.as_ptr(), ?r) &*& ref_initialized::<Ptr>(r);
//@ ens ref_initialized::<Ptr>(r);
{
    let _r = n.as_ref();
}

fn main() {}
