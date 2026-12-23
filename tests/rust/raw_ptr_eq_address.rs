// `==` and `!=` on raw pointers compare what Rust compares: the address of a thin pointer, and the address and the metadata of a
// wide one. Never the provenance. (verify_expr.ml, WOperation Eq/Neq, the `is_rust` arm.) Lines marked should_fail must be refused.
#![allow(dead_code)]

// Positive: the ZST branch of vec::IntoIter::next. `end` is `ptr` plus n bytes; each step takes one byte off `end`; the loop stops at
// `ptr == end`. From `ptr != end` follows `n - k != 0`, so the step keeps the invariant and k never passes n.
unsafe fn zst_count(ptr: *const (), n: usize) -> usize
//@ req ptr as usize + n <= usize::MAX;
//@ ens result == n;
{
    let mut end = ptr.wrapping_byte_add(n);
    //@ ptr_wrapping_add_u8_address(ptr as *u8, n);
    let mut k: usize = 0;
    loop {
        //@ inv 0 <= k &*& k <= n &*& end as usize == ptr as usize + (n - k);
        if ptr == end {
            break;
        }
        //@ assert n - k != 0;
        //@ ptr_wrapping_sub_u8_address(end as *u8, 1);
        end = end.wrapping_byte_sub(1);
        k += 1;
    }
    k
}

// Positive: `!=` is the address, also with wrapping: `end` is n bytes on, n != 0 exactly when `ptr != end`.
unsafe fn ne_iff_len(ptr: *const (), n: usize) -> bool
//@ req 0 <= ptr as usize &*& ptr as usize <= usize::MAX;
//@ ens result == (n != 0);
{
    let end = ptr.wrapping_byte_add(n);
    //@ ptr_wrapping_add_u8_address(ptr as *u8, n);
    ptr != end
}

// Positive: equal means equal addresses.
unsafe fn eq_gives_address(p: *mut u8, q: *mut u8)
//@ req true;
//@ ens true;
{
    if p == q {
        //@ assert p as usize == q as usize;
    } else {
        //@ assert p as usize != q as usize;
    }
}

// Positive: a pointer with no provenance and a real pointer with the same address are equal, as in Rust.
unsafe fn without_provenance_equal(a: *mut u8)
//@ req *a |-> _;
//@ ens *a |-> _;
{
    let q: *mut u8 = std::ptr::without_provenance_mut(a as usize);
    let r = q == a;
    //@ assert r == true;
}

// Must fail: equal addresses say nothing about the provenance. (One past the end of one allocation can be the start of the next.)
unsafe fn eq_not_provenance(p: *mut u8, q: *mut u8)
//@ req true;
//@ ens true;
{
    if p == q {
        //@ assert p == q; //~should_fail
    }
}

// Must fail: nor is the pointer from without_provenance the same VeriFast pointer as a real one with that address.
unsafe fn without_provenance_not_same(a: *mut u8)
//@ req *a |-> _;
//@ ens *a |-> _;
{
    let q: *mut u8 = std::ptr::without_provenance_mut(a as usize);
    if q == a {
        //@ assert q == a; //~should_fail
    }
}

// Must fail: one past the end of `a` and the start of `b` can be equal at run time, or not; neither outcome is known.
unsafe fn adjacent_unknown(a: *mut u8, b: *mut u8)
//@ req *a |-> _ &*& *b |-> _ &*& pointer_within_limits(a + 1) == true;
//@ ens *a |-> _ &*& *b |-> _;
{
    let a_end = a.add(1);
    let r = a_end != b;
    //@ assert r == true; //~should_fail
}

unsafe fn adjacent_unknown_eq(a: *mut u8, b: *mut u8)
//@ req *a |-> _ &*& *b |-> _ &*& pointer_within_limits(a + 1) == true;
//@ ens *a |-> _ &*& *b |-> _;
{
    let a_end = a.add(1);
    let r = a_end == b;
    //@ assert r == false; //~should_fail
}

// Must fail: a wrapping round trip comes back to the same address, so it is equal to the original; claiming not is refused.
unsafe fn round_trip_equal(a: *mut u8, n: usize)
//@ req *a |-> _;
//@ ens *a |-> _;
{
    let q = a.wrapping_byte_sub(n).wrapping_byte_add(n);
    let r = q == a;
    //@ assert r == false; //~should_fail
}

// Must fail: address 0 is null, however it was made.
unsafe fn wrap_to_zero_is_null(a: *mut u8)
//@ req *a |-> _;
//@ ens *a |-> _;
{
    let q = a.wrapping_byte_sub(a as usize);
    //@ ptr_wrapping_sub_u8_address(a, a as usize);
    let r = q == std::ptr::null_mut();
    //@ assert r == false; //~should_fail
}

// Positive: wide pointers with the same address and the same length are equal; with different lengths, not.
unsafe fn wide_same_len(a: *mut u8)
//@ req true;
//@ ens true;
{
    let s1 = std::ptr::slice_from_raw_parts_mut(a, 1);
    let s2 = std::ptr::slice_from_raw_parts_mut(a, 1);
    let r = s1 == s2;
    //@ assert r == true;
}

unsafe fn wide_other_len(a: *mut u8)
//@ req true;
//@ ens true;
{
    let s1 = std::ptr::slice_from_raw_parts_mut(a, 1);
    let s2 = std::ptr::slice_from_raw_parts_mut(a, 2);
    let r = s1 != s2;
    //@ assert r == true;
}

// Must fail: wide pointers with the same address and different lengths are not equal.
unsafe fn wide_other_len_refused(a: *mut u8)
//@ req true;
//@ ens true;
{
    let s1 = std::ptr::slice_from_raw_parts_mut(a, 1);
    let s2 = std::ptr::slice_from_raw_parts_mut(a, 2);
    let r = s1 == s2;
    //@ assert r == true; //~should_fail
}

// Must fail: wide pointers with the same length, from different allocations: equal exactly when the addresses are, which is unknown.
unsafe fn wide_two_allocations(a: *mut u8, b: *mut u8)
//@ req *a |-> _ &*& *b |-> _ &*& pointer_within_limits(a + 1) == true;
//@ ens *a |-> _ &*& *b |-> _;
{
    let s1 = std::ptr::slice_from_raw_parts_mut(a.add(1), 0);
    let s2 = std::ptr::slice_from_raw_parts_mut(b, 0);
    let r = s1 == s2;
    //@ assert r == false; //~should_fail
}

// Must fail: equal wide pointers do not have the same provenance.
unsafe fn wide_eq_not_provenance(a: *mut [u8], b: *mut [u8])
//@ req true;
//@ ens true;
{
    if a == b {
        //@ assert ptr_len(a) == ptr_len(b);
        //@ assert a == b; //~should_fail
    }
}

fn main() {}
