// A shared borrow of an immutable local that needs no drop is not tracked (the reference is the local's address),
// but reborrows of it (`&*r`, also through `ManuallyDrop::deref`) need ref_initialized: the borrow now provides a
// dummy fraction of it. A mutable local is still tracked: borrowing it needs precreate_ref/init_ref (should_fail).

use std::mem::ManuallyDrop;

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
    std::ptr::copy_nonoverlapping(&*tmp, q, 1);
    //@ open [1/2]array::<u8>(tp + 1, 0, nil);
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
