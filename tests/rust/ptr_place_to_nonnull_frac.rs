// The fractional views of a `*T` place as a NonNull<T> place (std/lib.rsspec, beside ptr_place_to_NonNull). Lines marked
// should_fail must be refused.
#![allow(dead_code)]
use std::ptr::NonNull;

// Positive: a fraction of a `*const T` place is read as a NonNull<T>, and the view is turned back.
unsafe fn read_as_nonnull(p: *const *const u32) -> NonNull<u32>
//@ req [?f](*p |-> ?v) &*& v as usize != 0;
//@ ens [f](*p |-> v) &*& result.as_ptr() == v;
{
    //@ std::ptr::ptr_place_to_NonNull_frac::<u32>(p);
    let nn = *(p as *const NonNull<u32>);
    //@ std::ptr::NonNull_place_to_ptr_frac::<u32>(p);
    nn
}

// A null pointer is not a NonNull.
unsafe fn null_view(p: *const *const u32)
//@ req [?f](*p |-> ?v) &*& v as usize == 0;
//@ ens true;
{
    //@ std::ptr::ptr_place_to_NonNull_frac::<u32>(p); //~should_fail
    std::process::abort();
}

// A half view does not turn into the whole chunk.
unsafe fn amplify(p: *const *const u32)
//@ req [1/2](*p |-> ?v) &*& v as usize != 0;
//@ ens true;
{
    //@ std::ptr::ptr_place_to_NonNull_frac::<u32>(p);
    //@ std::ptr::NonNull_place_to_ptr::<u32>(p); //~should_fail
    std::process::abort();
}

// The two views of the same half do not add up to more than one.
unsafe fn mix(p: *const *const u32)
//@ req [1/2](*p |-> ?v) &*& v as usize != 0;
//@ ens true;
{
    //@ std::ptr::ptr_place_to_NonNull_frac::<u32>(p);
    //@ std::ptr::NonNull_place_to_ptr_frac::<u32>(p);
    //@ assert [1/2](*p |-> v);
    //@ assert [1/2](*p |-> v) &*& [1/2](*p |-> v); //~should_fail
    std::process::abort();
}

// Nothing false follows.
unsafe fn no_false(p: *const *const u32)
//@ req [?f](*p |-> ?v) &*& v as usize != 0;
//@ ens [f](*p |-> v);
{
    //@ std::ptr::ptr_place_to_NonNull_frac::<u32>(p);
    //@ std::ptr::NonNull_place_to_ptr_frac::<u32>(p);
    //@ assert false; //~should_fail
}

fn main() {}
