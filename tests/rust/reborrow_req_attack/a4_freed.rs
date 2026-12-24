// reborrow-req attack (2026-12-24), a4: `&*s` after the memory of s was freed (dealloc). The proof then holds only
// ref_initialized::<S>, made from nothing (S's fields are all UnsafeCells, G258). The reborrow must be refused.
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::cell::UnsafeCell;
pub struct S { c: UnsafeCell<u8> }

unsafe fn reborrow_freed()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let layout = Layout::from_size_align_unchecked(1, 1);
    let p = alloc(layout);
    if p.is_null() {
        handle_alloc_error(layout);
    }
    //@ open array_::<u8>(p, 1, _);
    p.write(7);
    let x = std::ptr::slice_from_raw_parts_mut(p, 1);
    //@ let r0 = precreate_slice_ref::<u8>(x as *u8, 1);
    //@ open slice_ref_init_perm::<u8>(r0, _, 1);
    //@ open slice_ref_init_perm::<u8>(r0 + 1, _, 0);
    //@ init_ref_readonly::<u8>(r0, 1/2);
    //@ close slice_ref_initialized::<u8>(r0 + 1, 0);
    //@ close slice_ref_initialized::<u8>(r0, 1);
    //@ close [1/2]array::<u8>(r0 + 1, 0, nil);
    //@ close [1/2]array::<u8>(r0, 1, cons(7, nil));
    let s: &[u8] = &*x;
    //@ open [1/2]array::<u8>(r0, 1, _);
    //@ open [1/2]array::<u8>(r0 + 1, 0, _);
    //@ open slice_ref_initialized::<u8>(r0, 1);
    //@ open slice_ref_initialized::<u8>(r0 + 1, 0);
    //@ end_ref_readonly::<u8>(r0);
    //@ close array_::<u8>(p + 1, 0, _);
    //@ close array_::<u8>(p, 1, _);
    dealloc(p, layout);
    if (p as usize) % std::mem::align_of::<S>() != 0 || std::mem::size_of::<S>() != 1 { std::process::abort(); }
    //@ assert is_valid_ref_address(r0 as *S) == true;
    //@ close_ref_initialized_S(r0 as *S, 1/2);
    let t: &[u8] = &*s; //~should_fail
    let _n = t.len();
    std::process::abort();
}

fn main() {}
