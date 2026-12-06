// Wrapping pointer arithmetic (`wrapping_add`, `wrapping_sub` on raw pointers): never UB, so not checked against
// limits; it equals ordinary pointer arithmetic only when the result is known to be within limits.

#![allow(dead_code)]

// Stepping one before the start of an allocation and back is fine (as in core's slice::sort bidirectional_merge,
// whose `left_rev` pointer can end at `src - 1` and is only used through `wrapping_add(1)`).
unsafe fn step_back_and_forth(p: *const u8) -> *const u8
//@ req ptr_wrapping_sub(p, 1) as usize != 0;
//@ ens result == p;
{
    let q = p.wrapping_sub(1);
    q.wrapping_add(1)
}

// The address is always restored.
unsafe fn step_back_and_forth_address(p: *const u8) -> *const u8
//@ req true;
//@ ens result as usize == p as usize;
{
    let q = p.wrapping_sub(1);
    q.wrapping_add(1)
}

// The pointer itself is not known to be, if the pointer in between might have address 0 (see prelude_core.rsspec).
unsafe fn step_back_and_forth_via_zero(p: *const u8) -> *const u8
//@ req true;
//@ ens result == p; //~should_fail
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

// SOUNDNESS. `end` is one past the end of an allocation; `q` points to the start of another one, which happens to come right after it.
// Wrapped to address 0, both are the null pointer to VeriFast. Wrapping them back must not give `end == q`, provenance included:
// `*end = 42` would be accepted, although `end` has no permission to access q's allocation.
unsafe fn equal_via_zero(end: *mut u8, q: *mut u8)
//@ req *q |-> ?v;
//@ ens *q |-> _;
{
    let n = end as usize;
    if n == q as usize {
        let w1 = end.wrapping_sub(n);
        let w2 = q.wrapping_sub(n);
        //@ produce_limits(w1);
        //@ produce_limits(w2);
        if w1 as usize == 0 && w2 as usize == 0 && w1 == w2 {
            //@ assert w1 == w2;
            //@ assert ptr_wrapping_add(w1, n) == ptr_wrapping_add(w2, n);
            *end = 42; //~should_fail
        }
    }
}

// That a wrapped pointer is assumed to be within the limits of ITS provenance says nothing about the limits of the original pointer:
// the result might be out of bounds, so ordinary arithmetic is still rejected.
unsafe fn wrapped_limits_not_transferred(p: *const u8, k: usize) -> *const u8
//@ req k <= isize::MAX;
//@ ens true;
{
    let w = p.wrapping_sub(k);
    //@ produce_limits(w);
    //@ assert pointer_within_limits(w) == true;
    p.sub(k) //~should_fail
}

unsafe fn wrapped_provenance_unknown(p: *const u8, k: usize)
//@ req true;
//@ ens true;
{
    let w = p.wrapping_sub(k);
    //@ produce_limits(w);
    //@ assert (w as pointer).provenance == (p as pointer).provenance; //~should_fail
}

// Nor can ordinary arithmetic start from a wrapped pointer.
unsafe fn add_to_wrapped(p: *const u8, k: usize) -> *const u8
//@ req 1 <= k &*& k <= isize::MAX;
//@ ens true;
{
    let w = p.wrapping_sub(k);
    //@ produce_limits(w);
    w.add(k) //~should_fail
}

// Nor from one that was wrapped to address 0 and back: the limits of the null provenance cover all addresses, but those of p do not.
unsafe fn add_via_zero(p: *const u8) -> *const u8
//@ req p as usize + 1000 <= usize::MAX;
//@ ens true;
{
    let n = p as usize;
    let w = p.wrapping_sub(n);
    //@ produce_limits(w);
    if w as usize == 0 {
        //@ ptr_provenance_min_addr_zero((w as pointer).provenance);
        //@ ptr_wrapping_add_in_limits(w, n); //~should_fail
        let r = w.wrapping_add(n);
        return r.add(1000);
    }
    p
}

fn main() {}
