// verifast_options{ignore_unwind_paths}
#![feature(staged_api)]
#![stable(feature = "rust1", since = "1.0.0")]
#![feature(allocator_api)]
#![feature(allocator_ext)]

// Ch10: in a `staged_api` crate (as the standard library is) rustc counts an impl gated on an unstable feature
// (`impl AllocatorNightly for Global`, which `Vec::drain` needs) only in Codegen mode. VeriFast's bound check retries
// there, so the call can be verified.

#[stable(feature = "rust1", since = "1.0.0")]
pub unsafe fn f(v: &mut Vec<u8>)
//@ req thread_token(?t) &*& *v |-> ?v0 &*& std::vec::Vec::<u8, std::alloc::Global>(v0, ?cap, ?elems) &*& 2 <= length(elems);
//@ ens thread_token(t) &*& *v |-> ?v1 &*& std::vec::Vec::<u8, std::alloc::Global>(v1, cap, drop(1, elems));
{
    v.drain(0..1);
}

fn main() {}
