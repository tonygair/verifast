// `&mut []` (rustc's promoted empty array) is a reference: non-null and aligned for the element type, and within the limits of its
// provenance (promoted_empty_array_ref in bin/rust/aliasing.rsspec, 2026-12-23). Nothing more: not a given address, not that the next
// element's address is within limits. And a borrow of an empty array behind a raw pointer gets no such fact.

pub struct S<T> {
    v: *mut [T],
}

impl<T> S<T> {
    unsafe fn set_empty(&mut self)
    //@ req (*self).v |-> ?v0;
    //@ ens (*self).v |-> ?v1 &*& v1.len() == 0 &*& slice_ptr_valid::<T>(v1 as *T, 0) == true &*& pointer_within_limits(v1 as *T) == true;
    {
        self.v = &mut [];
    }

    unsafe fn set_empty_past_end(&mut self)
    //@ req (*self).v |-> ?v0;
    //@ ens (*self).v |-> ?v1 &*& pointer_within_limits((v1 as *T) + 1) == true; //~should_fail
    {
        self.v = &mut [];
    }

    unsafe fn set_empty_at_one(&mut self)
    //@ req (*self).v |-> ?v0;
    //@ ens (*self).v |-> ?v1 &*& (v1 as *T) as usize == 1; //~should_fail
    {
        self.v = &mut [];
    }
}

unsafe fn raw_empty(p: *mut [u8; 0]) -> *mut [u8]
//@ req true;
//@ ens slice_ptr_valid::<u8>(result as *u8, 0) == true; //~should_fail
{
    let r: &mut [u8] = unsafe { &mut *p };
    r
}

fn main() {}
