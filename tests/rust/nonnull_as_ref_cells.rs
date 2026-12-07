// SOUNDNESS (G258). The contract of NonNull::as_ref does not ask for the memory, and ref_initialized does not show it for a struct with an UnsafeCell.
// Here it is freed memory. So VeriFast refuses such a call.
#![allow(dead_code)]
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::cell::UnsafeCell;
use std::ptr::NonNull;
pub struct S { v: UnsafeCell<u32> }
//@ pred <S>.own(t, s) = true;
unsafe fn dangling()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<S>();
    let q = alloc(layout) as *mut S;
    if q.is_null() { handle_alloc_error(layout); }
    //@ std::alloc::alloc_aligned(q as *u8);
    //@ from_u8s_(q);
    //@ points_to__limits(q);
    //@ to_u8s_(q);
    let n = NonNull::new_unchecked(q);
    //@ let r = precreate_ref(q);
    //@ close_ref_initialized_S(r, 1);
    dealloc(q as *mut u8, layout);
    let _a = n.as_ref(); //~should_fail
    //@ leak ref_init_perm(_, _) &*& ref_initialized(_);
}
fn main() {}
