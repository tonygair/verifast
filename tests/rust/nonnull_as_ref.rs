// SOUNDNESS (G270). NonNull::as_ref and as_mut make a new reference, from memory that the caller has to show.
#![allow(invalid_reference_casting)]
use std::cell::UnsafeCell;
use std::ptr::NonNull;

unsafe fn read_it(p: *mut u8) -> u8
//@ req *p |-> ?b &*& p as usize != 0;
//@ ens *p |-> b &*& result == b;
//@ on_unwind_ens false;
{
    let mut n: NonNull<u8> = NonNull::new_unchecked(p);
    //@ let n0 = precreate_ref(&n);
    //@ std::ptr::init_ref_NonNull(n0, 1/2);
    //@ let r0 = precreate_ref(p);
    //@ init_ref_readonly(r0, 1/2);
    let r = NonNull::as_ref(&n);
    let v = *r;
    //@ end_ref_readonly(r0);
    //@ std::ptr::end_ref_NonNull(n0);
    n = NonNull::new_unchecked(p);
    v
}

unsafe fn write_it(p: *mut u8)
//@ req *p |-> ?b &*& p as usize != 0;
//@ ens *p |-> 8;
//@ on_unwind_ens false;
{
    let mut n: NonNull<u8> = NonNull::new_unchecked(p);
    let r = NonNull::as_mut(&mut n);
    *r = 8;
    //@ end_ref_mut_::<u8>();
}

// A write through a `&u8`, without evidence for the reference.
unsafe fn write_through_ref(p: *mut u8)
//@ req *p |-> ?b &*& p as usize != 0;
//@ ens *p |-> 8;
//@ on_unwind_ens false;
{
    let mut n: NonNull<u8> = NonNull::new_unchecked(p);
    //@ let n0 = precreate_ref(&n);
    //@ std::ptr::init_ref_NonNull(n0, 1/2);
    let r = NonNull::as_ref(&n); //~should_fail
    //@ std::ptr::end_ref_NonNull(n0);
    let w = r as *const u8 as *mut u8;
    *w = 8;
    n = NonNull::new_unchecked(p);
}

// The same, with the evidence.
unsafe fn write_through_ref2(p: *mut u8)
//@ req *p |-> ?b &*& p as usize != 0;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut n: NonNull<u8> = NonNull::new_unchecked(p);
    //@ let n0 = precreate_ref(&n);
    //@ std::ptr::init_ref_NonNull(n0, 1/2);
    //@ let r0 = precreate_ref(p);
    //@ init_ref_readonly(r0, 1/2);
    let r = NonNull::as_ref(&n);
    //@ end_ref_readonly(r0);
    //@ std::ptr::end_ref_NonNull(n0);
    let w = r as *const u8 as *mut u8;
    *w = 8; //~should_fail
    n = NonNull::new_unchecked(p);
}

// A `&UnsafeCell<u8>` to the byte after the one that `r` refers to.
unsafe fn neighbour<'a>(r: &'a u8)
//@ req pointer_within_limits(r as *u8 + 1) == true &*& r as *u8 as usize + 1 != 0 &*& *(ref_origin(r as *u8) + 1) |-> 7;
//@ ens *(ref_origin(r as *u8) + 1) |-> 8;
//@ on_unwind_ens false;
{
    let q = (r as *const u8).add(1) as *mut UnsafeCell<u8>;
    // Since G284's repair, a call with an UnsafeCell in its generic arguments is refused, so this is where it fails now.
    let mut n: NonNull<UnsafeCell<u8>> = NonNull::new_unchecked(q); //~should_fail
    //@ let n0 = precreate_ref(&n);
    //@ std::ptr::init_ref_NonNull(n0, 1/2);
    let s: &'a UnsafeCell<u8> = NonNull::as_ref(&n);
    //@ std::ptr::end_ref_NonNull(n0);
    UnsafeCell::get(s).write(8);
    n = NonNull::new_unchecked(q);
}

// Two `&mut u8` to one byte, the first used after the second.
unsafe fn two_muts(p: *mut u8)
//@ req *p |-> ?b0&*& p as usize != 0;
//@ ens *p |-> 1;
//@ on_unwind_ens false;
{
    let mut n: NonNull<u8> = NonNull::new_unchecked(p);
    let a = NonNull::as_mut(&mut n);
    let b = NonNull::as_mut(&mut n); //~should_fail
    *b = 2;
    *a = 1;
}

fn main() {}
