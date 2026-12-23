// The spec of `NonNull::<T>::dangling` (std/lib.rsspec), and the `cast_slice` method of raw pointers with unwind paths on.
// Lines marked should_fail must be refused.
#![allow(dead_code)]
#![feature(ptr_alignment_type)]
#![feature(ptr_cast_slice)]
use std::ptr::NonNull;

// The proof of the spec: core's body of dangling (ptr/non_null.rs), verified against the spec that std/lib.rsspec gives
// dangling, from the specs of the calls in it. (It is `unsafe` here only so that VeriFast does not ask for the ownership of
// the result, which the spec in std/lib.rsspec does not give either: NonNull owns nothing, see close_NonNull_own.)
unsafe fn dangling_body<T>() -> NonNull<T>
//@ req true;
//@ ens result == std::ptr::NonNull::without_provenance(std::mem::Alignment::new(std::mem::align_of::<T>()).as_nonzero_usize());
//@ on_unwind_ens false;
{
    let align = core::mem::Alignment::of::<T>();
    NonNull::without_provenance(align.as_nonzero_usize())
}

// Positive: the address is the alignment of T, for any Sized T.
unsafe fn dangling_addr<T>() -> NonNull<T>
//@ req true;
//@ ens result.as_ptr() as usize == std::mem::align_of::<T>() &*& result.as_ptr() as usize != 0 &*& result.as_ptr() as usize % std::mem::align_of::<T>() == 0;
//@ on_unwind_ens false;
{
    let d = NonNull::<T>::dangling();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::mem::Alignment_as_nonzero_usize_new(std::mem::align_of::<T>());
    //@ div_rem_nonneg(std::mem::align_of::<T>(), std::mem::align_of::<T>());
    //@ div_rem_nonneg_unique(std::mem::align_of::<T>(), std::mem::align_of::<T>(), 1, 0);
    d
}

// Positive: the same for u32, whose alignment the target fixes.
unsafe fn dangling_u32() -> NonNull<u32>
//@ req true;
//@ ens result.as_ptr() as usize == std::mem::align_of::<u32>();
//@ on_unwind_ens false;
{
    let d = NonNull::<u32>::dangling();
    //@ std::alloc::is_valid_layout_size_of_align_of::<u32>();
    //@ std::mem::Alignment_as_nonzero_usize_new(std::mem::align_of::<u32>());
    d
}

// Positive: a slice pointer made from it with cast_slice (this is what vec::IntoIter::advance_back_by does for a ZST).
unsafe fn dangling_slice<T>(n: usize) -> *mut [T]
//@ req true;
//@ ens result as *T as usize == std::mem::align_of::<T>() &*& result.len() == n;
//@ on_unwind_ens false;
{
    let d = NonNull::<T>::dangling();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::mem::Alignment_as_nonzero_usize_new(std::mem::align_of::<T>());
    d.as_ptr().cast_slice(n)
}

// cast_slice on `*const T` too.
fn cast_slice_const(p: *const u8, n: usize) -> *const [u8]
//@ req true;
//@ ens result as *u8 == p &*& result.len() == n;
//@ on_unwind_ens false;
{
    p.cast_slice(n)
}

// Refused: the address is not something else.
unsafe fn dangling_wrong_addr()
//@ req true;
//@ ens true;
{
    let d = NonNull::<u32>::dangling();
    //@ std::alloc::is_valid_layout_size_of_align_of::<u32>();
    //@ std::mem::Alignment_as_nonzero_usize_new(std::mem::align_of::<u32>());
    //@ assert d.as_ptr() as usize == std::mem::align_of::<u32>() + 1; //~should_fail
}

// Refused: the address is not known without the lemmas (the spec says only what the body does).
unsafe fn dangling_addr_unproved()
//@ req true;
//@ ens true;
{
    let d = NonNull::<u64>::dangling();
    //@ assert d.as_ptr() as usize == std::mem::align_of::<u64>(); //~should_fail
}

// Refused: the pointer gives no access to memory, not even for a zero-sized read.
unsafe fn dangling_read()
//@ req true;
//@ ens true;
{
    let d = NonNull::<u32>::dangling();
    let _x = d.read(); //~should_fail
}

// Refused: the spec does not make the body's result anything else (a body that returns another pointer fails).
unsafe fn dangling_body_wrong<T>() -> NonNull<T>
//@ req true;
//@ ens result == std::ptr::NonNull::without_provenance(std::mem::Alignment::new(std::mem::align_of::<T>()).as_nonzero_usize()); //~should_fail
//@ on_unwind_ens false;
{
    let align = core::mem::Alignment::of::<u8>();
    NonNull::without_provenance(align.as_nonzero_usize())
}

// Refused: cast_slice keeps the length; it is not another one.
unsafe fn cast_slice_wrong_len(p: *mut u8, n: usize) -> *mut [u8]
//@ req n < 10;
//@ ens result.len() == n + 1; //~should_fail
//@ on_unwind_ens false;
{
    p.cast_slice(n)
}

fn main() {}
