// Wrapping pointer arithmetic (`wrapping_add`, `wrapping_sub` on raw pointers): never UB, so not checked against
// limits; it equals ordinary pointer arithmetic only when the result is known to be within limits.

#![allow(dead_code)]

// Stepping one before the start of an allocation and back is fine (as in core's slice::sort bidirectional_merge,
// whose `left_rev` pointer can end at `src - 1` and is only used through `wrapping_add(1)`).
unsafe fn step_back_and_forth(p: *const u8) -> *const u8
//@ req true;
//@ ens result == p;
{
    let q = p.wrapping_sub(1);
    q.wrapping_add(1)
}

// Zero offsets.
unsafe fn zero_offsets(p: *mut u8) -> *mut u8
//@ req true;
//@ ens result == p;
{
    p.wrapping_add(0).wrapping_sub(0)
}

// Within limits, wrapping arithmetic is ordinary arithmetic, so the result can be dereferenced.
unsafe fn read_next(p: *const u8) -> u8
//@ req [?f](*p |-> ?v0) &*& [f](*(p + 1) |-> ?v1);
//@ ens [f](*p |-> v0) &*& [f](*(p + 1) |-> v1) &*& result == v1;
{
    let q = p.wrapping_add(1);
    //@ points_to_limits(p + 1);
    //@ ptr_wrapping_add_in_limits(p, 1);
    *q
}

// Without the limits fact, a wrapped pointer is not known to equal ordinary arithmetic.
unsafe fn read_next_unknown(p: *const u8) -> u8
//@ req [?f](*p |-> ?v0) &*& [f](*(p + 1) |-> ?v1);
//@ ens [f](*p |-> v0) &*& [f](*(p + 1) |-> v1) &*& result == v1;
{
    let q = p.wrapping_add(1);
    *q //~should_fail
}

// One before the start can be formed, but not dereferenced.
unsafe fn read_before_start(p: *const u8) -> u8
//@ req [?f](*p |-> ?v0);
//@ ens [f](*p |-> v0);
{
    let q = p.wrapping_sub(1);
    *q //~should_fail
}

// Wrapping arithmetic is not ordinary arithmetic in general.
unsafe fn not_ordinary(p: *const u8) -> *const u8
//@ req true;
//@ ens result == p - 1; //~should_fail
{
    p.wrapping_sub(1)
}

fn main() {}
