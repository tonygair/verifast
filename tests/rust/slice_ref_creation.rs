// SOUNDNESS (G249, G323). A shared slice or string that is made from a raw pointer or a `&mut` needs evidence that the memory is there.
// Still open, and not tested here: such a slice that is used after the memory was freed or written, and slices made with `&mut *x` (G235).
#![allow(invalid_reference_casting)]
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::ptr::NonNull;

/*@

// Lemmas for whole slices, proved from those for a single value.

pred slice_ref_readonly_end_token<T>(p: *T, x: *T, n: i32, f: real) =
    ref_origin(p) == ref_origin(x) &*&
    if n <= 0 { true } else { ref_readonly_end_token::<T>(p, x, f) &*& slice_ref_readonly_end_token::<T>(p + 1, x + 1, n - 1, f) };

lem init_slice_ref_readonly<T>(p: *T)
    req slice_ref_init_perm::<T>(p, ?x, ?n) &*& [?f]array::<T>(x, n, ?vs) &*& 0 <= n;
    ens slice_ref_readonly_end_token::<T>(p, x, n, f/2) &*& [f/2]array::<T>(x, n, vs) &*& [f/2]array::<T>(p, n, vs) &*&
        slice_ref_initialized::<T>(p, n);
{
    open slice_ref_init_perm::<T>(p, x, n);
    open [f]array::<T>(x, n, vs);
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    if n > 0 {
        init_ref_readonly::<T>(p, 1/2);
        init_slice_ref_readonly::<T>(p + 1);
    }
    close [f/2]array::<T>(x, n, vs);
    close [f/2]array::<T>(p, n, vs);
    close slice_ref_initialized::<T>(p, n);
    close slice_ref_readonly_end_token::<T>(p, x, n, f/2);
}

lem end_slice_ref_readonly<T>(p: *T)
    req slice_ref_readonly_end_token::<T>(p, ?x, ?n, ?f) &*& [f]array::<T>(p, n, ?vs) &*& slice_ref_initialized::<T>(p, n) &*& 0 <= n;
    ens [f]array::<T>(x, n, vs);
{
    open slice_ref_readonly_end_token::<T>(p, x, n, f);
    open slice_ref_initialized::<T>(p, n);
    open [f]array::<T>(p, n, vs);
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    if n > 0 {
        end_ref_readonly::<T>(p);
        end_slice_ref_readonly::<T>(p + 1);
    }
    close [f]array::<T>(x, n, vs);
}

pred slice_ref_initialized_borrow<T>(k: lifetime_t, p: *T, n: i32) =
    if n <= 0 { true } else { [_]frac_borrow(k, ref_initialized_::<T>(p)) &*& slice_ref_initialized_borrow::<T>(k, p + 1, n - 1) };

lem init_slice_ref_share<T>(k: lifetime_t, t: thread_id_t, p: *T)
    nonghost_callers_only
    req slice_ref_init_perm::<T>(p, ?x, ?n) &*& type_interp::<T>() &*& [_]array_share::<T>(k, t, x, n) &*& [?q]lifetime_token(k) &*& 0 <= n;
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, p, n) &*& slice_ref_initialized_borrow::<T>(k, p, n);
{
    open slice_ref_init_perm::<T>(p, x, n);
    open array_share::<T>(k, t, x, n);
    if n > 0 {
        init_ref_share::<T>(k, t, p);
        init_slice_ref_share::<T>(k, t, p + 1);
    }
    close array_share::<T>(k, t, p, n);
    leak array_share::<T>(k, t, p, n);
    close slice_ref_initialized_borrow::<T>(k, p, n);
}

@*/

// ---- Slices: accepted

unsafe fn read(s: &[u8]) -> u8
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& s.len() == 2;
//@ ens [f](s as *u8)[..s.len()] |-> vs &*& result == nth(0, vs);
//@ on_unwind_ens false;
{
    let q = s as *const [u8] as *const u8;
    //@ open [f]array(s as *u8, 2, vs);
    *q
}

// Read through the new slice, end it, then write.
unsafe fn read_then_write(s: *mut [u8])
//@ req (s as *u8)[..2] |-> ?vs0 &*& s.len() == 2 &*& slice_ptr_valid::<u8>(s as *u8, 2) == true;
//@ ens (s as *u8)[..2] |-> ?vs1;
//@ on_unwind_ens false;
{
    let p = s as *mut u8;
    //@ let r0 = precreate_slice_ref::<u8>(s as *u8, 2);
    //@ init_slice_ref_readonly::<u8>(r0);
    read(&*s);
    //@ end_slice_ref_readonly::<u8>(r0);
    //@ open array(s as *u8, 2, _);
    *p = 1;
}

// An empty slice needs no memory. Each one needs its own setup.
unsafe fn two_empty(x: *mut [u8])
//@ req x.len() == 0 &*& slice_ptr_valid::<u8>(x as *u8, 0) == true;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let r0 = precreate_slice_ref::<u8>(x as *u8, 0);
    //@ let r1 = precreate_slice_ref::<u8>(x as *u8, 0);
    //@ close slice_ref_initialized::<u8>(r0, 0);
    //@ close slice_ref_initialized::<u8>(r1, 0);
    let _s = &*x;
    let _t = &*x;
    std::process::abort();
}

// From a reference to an array: no slice is made from a raw pointer here.
unsafe fn array_as_slice(x: *mut [u8; 2]) -> *const u8
//@ req *x |-> ?v;
//@ ens *x |-> v;
//@ on_unwind_ens false;
{
    //@ let r0 = precreate_ref(x);
    //@ init_ref_readonly(r0, 1/2);
    let s: &[u8] = &*x;
    //@ Array_to_array::<u8, 2>(r0);
    let t: &[u8] = &*s;
    let p = t as *const [u8] as *const u8;
    //@ array_to_Array::<u8, 2>(r0);
    //@ end_ref_readonly(r0);
    p
}

fn literal() -> bool
//@ req true;
//@ ens !result;
//@ on_unwind_ens false;
{
    let s: &str = "a";
    s.is_empty()
}

fn constant_array() -> usize
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == 2;
//@ on_unwind_ens false;
{
    let s: &[u8] = &[1, 2];
    let n = s.len();
    //@ leak <&'static [u8; 2]>.own(t, _);
    n
}

unsafe fn len_then_freed()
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
    let _n = <[u8]>::len(s);
    //@ open [1/2]array::<u8>(r0, 1, _);
    //@ open [1/2]array::<u8>(r0 + 1, 0, _);
    //@ open slice_ref_initialized::<u8>(r0, 1);
    //@ open slice_ref_initialized::<u8>(r0 + 1, 0);
    //@ end_ref_readonly::<u8>(r0);
    //@ close array_::<u8>(p + 1, 0, _);
    //@ close array_::<u8>(p, 1, _);
    dealloc(p, layout);
    std::process::abort();
}

// ---- Slices: refused

unsafe fn slice_of_freed()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    let layout = Layout::from_size_align_unchecked(1, 1);
    let p = alloc(layout);
    if p.is_null() {
        handle_alloc_error(layout);
    }
    dealloc(p, layout);
    let x = std::ptr::slice_from_raw_parts_mut(p, 1);
    let _s: &[u8] = &*x; //~should_fail
    std::process::abort();
}

unsafe fn write_through_slice(s: *mut [u8])
//@ req (s as *u8)[..1] |-> ?vs &*& s.len() == 1 &*& slice_ptr_valid::<u8>(s as *u8, 1) == true;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let r0 = precreate_slice_ref::<u8>(s as *u8, 1);
    //@ open slice_ref_init_perm::<u8>(r0, _, 1);
    //@ open array(s as *u8, 1, vs);
    //@ init_ref_readonly::<u8>(r0, 1/2);
    //@ close slice_ref_initialized::<u8>(r0 + 1, 0);
    //@ close slice_ref_initialized::<u8>(r0, 1);
    let r: &[u8] = &*s;
    let q = r as *const [u8] as *mut u8;
    let _x = *q;
    *q = 8; //~should_fail
}

// The setup is for length 1, the slice has length 2.
unsafe fn setup_too_short(x: *mut [u8])
//@ req [?f](x as *u8)[..1] |-> ?vs &*& x.len() == 2 &*& slice_ptr_valid::<u8>(x as *u8, 2) == true;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let r0 = precreate_slice_ref::<u8>(x as *u8, 1);
    //@ open slice_ref_init_perm::<u8>(r0, _, 1);
    //@ open [f]array::<u8>(x as *u8, 1, vs);
    //@ init_ref_readonly::<u8>(r0, 1/2);
    //@ close slice_ref_initialized::<u8>(r0 + 1, 0);
    //@ close slice_ref_initialized::<u8>(r0, 1);
    let _s = &*x; //~should_fail
    std::process::abort();
}

unsafe fn setup_used_twice(x: *mut [u8])
//@ req x.len() == 0 &*& slice_ptr_valid::<u8>(x as *u8, 0) == true;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let r0 = precreate_slice_ref::<u8>(x as *u8, 0);
    //@ close slice_ref_initialized::<u8>(r0, 0);
    let _s = &*x;
    let _t = &*x; //~should_fail
    std::process::abort();
}

// A negative length: no contradiction, and no slice has that length.
unsafe fn negative_length(x: *mut u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let r0 = precreate_slice_ref::<u8>(x, -1);
    //@ assert false; //~should_fail
}

// More elements than an i32 can count: no contradiction.
unsafe fn huge_length(x: *mut u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let r0 = precreate_slice_ref::<u8>(x, 5000000000);
    //@ open slice_ref_init_perm::<u8>(r0, _, ?n);
    //@ let r1 = precreate_slice_ref::<u8>(x, usize::MAX);
    //@ open slice_ref_init_perm::<u8>(r1, _, ?m);
    //@ open slice_ref_init_perm::<u8>(r1 + 1, _, _);
    //@ assert false; //~should_fail
}

// NonNull::as_ref for a slice, then a write. (A slice has no setup for as_ref, so honest calls are refused too; `&*n.as_ptr()` can be set up.)
unsafe fn nonnull_then_write(p: *mut u8)
//@ req *p |-> ?b &*& p as usize != 0;
//@ ens true;
//@ on_unwind_ens false;
{
    let x = std::ptr::slice_from_raw_parts_mut(p, 1);
    #[allow(unused_mut)]
    let mut n: NonNull<[u8]> = NonNull::new_unchecked(x);
    //@ let n0 = precreate_ref(&n);
    //@ init_ref_readonly(n0, 1/2);
    let s = NonNull::as_ref(&n); //~should_fail
    p.write(8);
    let _n = <[u8]>::len(s);
    std::process::abort();
}

// ---- Strings: accepted

// `.len()` on a `&mut str` makes a temporary `&str`.
unsafe fn len_of_mut_str(x: &mut str) -> usize
//@ req [?q](x as *u8)[..x.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& 0 < x.len();
//@ ens [q](x as *u8)[..x.len()] |-> bs &*& result == x.len();
//@ on_unwind_ens false;
{
    x.len()
}

// An empty string at the end of the memory.
unsafe fn empty_at_end(p: *mut u8) -> usize
//@ req [?f]p[..2] |-> ?bs &*& p as usize != 0;
//@ ens [f]p[..2] |-> bs &*& result == 0;
//@ on_unwind_ens false;
{
    //@ array_split(p, 2);
    let x = std::ptr::slice_from_raw_parts_mut(p.add(2), 0) as *const str;
    let s = &*x;
    //@ array_join(p);
    s.len()
}

unsafe fn second_half(p: *mut u8) -> usize
//@ req [?f]p[..2] |-> [65, 66];
//@ ens [f]p[..2] |-> [65, 66] &*& result == 1;
//@ on_unwind_ens false;
{
    //@ array_split(p, 1);
    let x = std::ptr::slice_from_raw_parts_mut(p.add(1), 1) as *const str;
    let s = &*x;
    //@ array_join(p);
    // `s.len()` reborrows s, which asks for evidence that its byte is there; create_str_ref says nothing about the new pointer (G249),
    // so the bytes at p + 1 cannot be shown to be its. Refused since reborrow-req.
    s.len() //~should_fail
}

// An empty string at a made-up address that is not null.
unsafe fn empty_made_up() -> usize
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let p = std::ptr::without_provenance_mut::<u8>(1);
    let x = std::ptr::slice_from_raw_parts_mut(p, 0) as *const str;
    //@ close array::<u8>(p, 0, nil);
    let s = &*x;
    //@ open array::<u8>(p, 0, _);
    s.len()
}

unsafe fn as_str<'a>(t: &'a str)
//@ req [?q](t as *u8)[..t.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [q](t as *u8)[..t.len()] |-> bs;
//@ on_unwind_ens false;
{
    #[allow(unused_mut)]
    let mut c = t.chars();
    //@ let c0 = precreate_ref(&c);
    //@ init_ref_readonly(c0, 1/2);
    let _u = std::str::Chars::as_str(&c);
    //@ end_ref_readonly(c0);
    #[allow(unused_mut)]
    let mut d = t.char_indices();
    //@ let d0 = precreate_ref(&d);
    //@ init_ref_readonly(d0, 1/2);
    let _v = std::str::CharIndices::as_str(&d);
    //@ end_ref_readonly(d0);
}

// ---- Strings: refused

unsafe fn str_of_freed(x: *const str)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let _s = &*x; //~should_fail
}

unsafe fn empty_str_at_null(x: *const str)
//@ req x.len() == 0 &*& (x as *u8)[..0] |-> ?bs;
//@ ens (x as *u8)[..0] |-> bs;
//@ on_unwind_ens false;
{
    let _s = &*x; //~should_fail
}

unsafe fn not_utf8(x: &mut str) -> usize
//@ req [?q](x as *u8)[..x.len()] |-> ?bs &*& 0 < x.len();
//@ ens [q](x as *u8)[..x.len()] |-> bs &*& result == x.len();
//@ on_unwind_ens false;
{
    x.len() //~should_fail
}

// A limit: honest, but nothing is known of the new pointer.
unsafe fn read_through_str(x: *const str) -> u8
//@ req (x as *u8)[..1] |-> ?bs &*& is_valid_utf8(bs) == true &*& x.len() == 1;
//@ ens (x as *u8)[..1] |-> bs;
//@ on_unwind_ens false;
{
    let s = &*x;
    //@ open array::<u8>(x as *u8, 1, _);
    *s.as_ptr() //~should_fail
}

// A comparison at run time does not tell the proof that the new pointer may be written through.
unsafe fn write_through_str(p: *mut u8)
//@ req *p |-> 65 &*& pointer_within_limits(p + 1) == true;
//@ ens true;
//@ on_unwind_ens false;
{
    let x = std::ptr::slice_from_raw_parts_mut(p, 1) as *const str;
    //@ close array::<u8>(p + 1, 0, nil);
    //@ close array::<u8>(p, 1, cons(65, nil));
    let s = &*x;
    //@ open array::<u8>(p, 1, _);
    let q = s as *const str as *const u8 as *mut u8;
    if q == p {
        *q = 66; //~should_fail
    }
    std::process::abort();
}

fn main() {}
