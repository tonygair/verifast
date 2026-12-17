// SOUNDNESS (G339). A shared borrow of an immutable local that needs no drop is not tracked: the reference is the local's address, and there is no
// ref_initialized for it. So reborrows of it (`&*r`, also through `ManuallyDrop::deref`) are refused. There was a `[_]ref_initialized` for them, but that
// was still there when the local was gone.
// A mutable local is tracked: borrowing it needs precreate_ref and init_ref.
#![allow(dead_code)]

use std::mem::ManuallyDrop;

unsafe fn read_immutable_local() -> u8
//@ req true;
//@ ens result == 7;
{
    let x = 7u8;
    let r = &x;
    *r
}

// Since find_skipped_shared_refs: a reborrow `&*r` where r is an immutable local whose only assignment is the skipped `&x` is skipped as
// well. It gives no chunk (G339's fault was a chunk that outlived x), only x's address, and the borrow checker keeps x alive while r and s are
// used. The read through s needs x's own points-to. A reborrow of a reference that came from elsewhere is still refused (reborrow_after_block).
unsafe fn reborrow_immutable_local() -> u8
//@ req true;
//@ ens result == 7;
{
    let x = 7u8;
    let r = &x;
    let s = &*r;
    *s
}

unsafe fn copy_from_manually_drop(p: *mut u8, q: *mut u8)
//@ req *p |-> ?v &*& q[..1] |-> _;
//@ ens *p |-> v &*& q[..1] |-> [v];
{
    let tmp = ManuallyDrop::new(std::ptr::read(p));
    //@ let tp = &tmp as *u8;
    //@ points_to_limits::<u8>(tp);
    //@ close [1/2]array::<u8>(tp + 1, 0, nil);
    std::ptr::copy_nonoverlapping(&*tmp, q, 1); //~should_fail
    //@ open [1/2]array::<u8>(tp + 1, 0, nil);
}

unsafe fn escape() -> *const u8
//@ req true;
//@ ens [_]ref_initialized(result); //~should_fail
{
    let s = 7u8;
    let r = &s;
    r as *const u8
}

unsafe fn read_as<U: Copy, T: Copy>(q: *mut U) -> T
//@ req *(q as *T) |-> ?v;
//@ ens *(q as *T) |-> v &*& result == v;
{
    *(q as *mut T)
}

// The block of s has ended, but p still has its address.
unsafe fn reborrow_after_block()
//@ req true;
//@ ens true;
{
    let p;
    {
        let s = 7u8;
        let mut k = &s;
        p = read_as::<&u8, &u8>(&raw mut k);
    }
    let _q = &*p; //~should_fail
}

unsafe fn reborrow_mutable_local() -> u8
//@ req true;
//@ ens true;
{
    let mut x = 7u8;
    x = x + 1;
    let r = &x; //~should_fail
    let s = &*r;
    *s
}

struct NeedsDrop(u8);
impl Drop for NeedsDrop { fn drop(&mut self) {} }

unsafe fn borrow_needs_drop_local()
//@ req true;
//@ ens true;
{
    let x = NeedsDrop(7);
    let r = &x; //~should_fail
    let s = &*r;
    std::mem::forget(x);
}

fn main() {}
