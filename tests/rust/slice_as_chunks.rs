// verifast_options{ignore_unwind_paths}
// The std spec of `[T]::as_chunks`. The caller shows that it can read the slice.
#![allow(dead_code)]
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

unsafe fn rest_of_70<'a>(xs: &'a [u8]) -> usize
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& xs.len() == 70;
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == 6;
{
    let (chunks, rest) = xs.as_chunks::<32>();
    //@ if chunks.len() < 2 {} else { if 2 < chunks.len() {} else {} }
    rest.len()
}

unsafe fn rest_is_empty<'a>(xs: &'a [u8]) -> usize
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs;
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == 0; //~should_fail
{
    let (_chunks, rest) = xs.as_chunks::<32>();
    rest.len()
}

unsafe fn consistent<'a>(xs: &'a [u8])
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs;
//@ ens false; //~should_fail
{
    let _r = xs.as_chunks::<32>();
}

unsafe fn no_access<'a>(xs: &'a [u8])
//@ req true;
//@ ens true;
{
    let _r = xs.as_chunks::<32>(); //~should_fail
}

// Only a part of the slice is there.
unsafe fn too_few<'a>(xs: &'a [u8])
//@ req [?f](xs as *u8)[..32] |-> ?vs &*& xs.len() == 64;
//@ ens [f](xs as *u8)[..32] |-> vs;
{
    let _r = xs.as_chunks::<32>(); //~should_fail
}

unsafe fn after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        handle_alloc_error(layout);
    }
    p.write(7);
    let x = std::ptr::slice_from_raw_parts_mut(p, 1);
    //@ let r = precreate_slice_ref::<u8>(x as *u8, 1);
    //@ open slice_ref_init_perm::<u8>(r, _, 1);
    //@ open slice_ref_init_perm::<u8>(r + 1, _, 0);
    //@ init_ref_readonly::<u8>(r, 1/2);
    //@ close slice_ref_initialized::<u8>(r + 1, 0);
    //@ close slice_ref_initialized::<u8>(r, 1);
    let xs: &[u8] = &*x;
    //@ open slice_ref_initialized::<u8>(r, 1);
    //@ open slice_ref_initialized::<u8>(r + 1, 0);
    //@ end_ref_readonly::<u8>(r);
    dealloc(p, layout);
    let _r = xs.as_chunks::<1>(); //~should_fail
}

fn main() {}
