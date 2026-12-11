// SOUNDNESS (G233). A `&UnsafeCell<T>` made from a raw pointer needs evidence that the memory is there. This accepted a reference to freed memory.
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::cell::UnsafeCell;

pub struct S {
    a: u32,
    v: UnsafeCell<u32>,
}

unsafe fn dangling()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u32>();
    let q = alloc(layout) as *mut UnsafeCell<u32>;
    if (q as *mut u8).is_null() { // Not `q.is_null()`: a call with an UnsafeCell in its generic arguments is refused (G284)
        handle_alloc_error(layout);
    }
    dealloc(q as *mut u8, layout);
    let _a: &UnsafeCell<u32> = &*q; //~should_fail
}

unsafe fn no_evidence(q: *const UnsafeCell<u32>)
//@ req true;
//@ ens true;
{
    let _a: &UnsafeCell<u32> = &*q; //~should_fail
}

unsafe fn field_no_evidence(q: *mut S)
//@ req pointer_within_limits(&(*q).v) == true;
//@ ens true;
{
    let _a: &UnsafeCell<u32> = &(*q).v; //~should_fail
}

// Through a reference that is itself behind a raw pointer: reading the reference needs evidence.
unsafe fn through_both(q: *mut &S)
//@ req true;
//@ ens true;
{
    let _a: &UnsafeCell<u32> = &(**q).v; //~should_fail
}

// With a fraction of the memory, also if it is not initialized.
unsafe fn evidence(q: *mut UnsafeCell<u32>)
//@ req [?f](*q |-?-> ?v);
//@ ens [f](*q |-?-> v);
{
    let _a: &UnsafeCell<u32> = &*q;
}

unsafe fn field_evidence(q: *mut S)
//@ req [?f](*q).v |-> ?v &*& pointer_within_limits(&(*q).v) == true;
//@ ens [f](*q).v |-> v;
{
    let _a: &UnsafeCell<u32> = &(*q).v;
}

// Through a reference, and for a local variable, nothing is needed, as before.
unsafe fn through_ref<'a>(s: &'a S) -> &'a UnsafeCell<u32>
//@ req pointer_within_limits(&(*s).v) == true;
//@ ens true;
{
    &s.v
}

unsafe fn local() -> u32
//@ req true;
//@ ens true;
{
    let c = UnsafeCell::new(3);
    let _a: &UnsafeCell<u32> = &c;
    0
}

// The content of a Box counts as reached through a raw pointer: the compiler goes through the pointer in the Box. Its owner has the evidence.
unsafe fn boxed(b: Box<UnsafeCell<u32>>) -> Box<UnsafeCell<u32>>
//@ req std::boxed::Box_in::<UnsafeCell<u32>, std::alloc::Global>(?t, b, ?id, ?v) &*& [?q]lifetime_token(id.lft);
//@ ens std::boxed::Box_in::<UnsafeCell<u32>, std::alloc::Global>(t, result, id, v) &*& [q]lifetime_token(id.lft);
{
    //@ let p = std::boxed::Box_separate_contents(&b);
    //@ open_points_to_at_lft(p, q);
    let _a: &UnsafeCell<u32> = &*b;
    //@ close_points_to_at_lft(p);
    //@ std::boxed::Box_unseparate_contents(&b);
    b
}

unsafe fn boxed_no_evidence(b: Box<UnsafeCell<u32>>)
//@ req std::boxed::Box_in::<UnsafeCell<u32>, std::alloc::Global>(?t, b, ?id, ?v);
//@ ens true;
{
    //@ let p = std::boxed::Box_separate_contents(&b);
    //@ leak points_to_at_lft(_, p, _);
    let _a: &UnsafeCell<u32> = &*b; //~should_fail
}

fn main() {}
