// `[T]::iter` and `[T]::is_empty` ask for std::slice::slice_alive on the slice's element pointer and length (G338; keyed so since
// Ch28, 2026-12-17). Each `//~should_fail` line must be refused, for the reason in the comment above it: the evidence must be for
// the same element pointer, length and element type, and it holds what it was made from until it is opened. The functions
// without one verify. Reference creation is checked.
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

// A `&[u8]` of length 1 whose byte has been freed (as ch22-holecheck-files/g338_views_after_free.rs).
unsafe fn freed_slice_ref<'a>() -> &'a [u8]
//@ req true;
//@ ens result.len() == 1;
{
    unsafe {
        let layout = Layout::new::<u8>();
        let p = alloc(layout);
        if p.is_null() { handle_alloc_error(layout) }
        *p = 65;
        //@ close array::<u8>(p + 1, 0, _);
        //@ close array::<u8>(p, 1, _);
        let m = std::slice::from_raw_parts_mut(p, 1);
        //@ let q = m as *u8;
        //@ open array::<u8>(q, 1, _);
        //@ points_to_limits(q);
        //@ let r = precreate_slice_ref::<u8>(q, 1);
        //@ open slice_ref_init_perm::<u8>(r, q, 1);
        //@ leak slice_ref_init_perm::<u8>(r + 1, q + 1, _);
        //@ init_ref_readonly::<u8>(r, 1/2);
        //@ points_to_limits(r);
        //@ close slice_ref_initialized::<u8>(r + 1, 0);
        //@ close slice_ref_initialized::<u8>(r, 1);
        let s: &[u8] = &*m;
        //@ open slice_ref_initialized::<u8>(r, 1);
        //@ end_ref_readonly::<u8>(r);
        //@ close array::<u8>(q, 1, _);
        //@ end_slice_mut::<u8>(q, p, 1);
        dealloc(p, layout);
        s
    }
}

// A1 (G338 hole, original repro): iter on a freed slice. No evidence.
unsafe fn a1_iter_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice_ref();
    let _it = s.iter(); //~should_fail
}

// A2 (G338 hole): is_empty on a freed slice. No evidence.
unsafe fn a2_is_empty_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice_ref();
    let _e = s.is_empty(); //~should_fail
}

// A3: evidence of length 0 (free to make: an empty slice has no memory) for the freed slice of length 1. Length mismatch.
unsafe fn a3_empty_evidence_for_freed()
//@ req true;
//@ ens true;
{
    let s = freed_slice_ref();
    //@ close std::slice::elems_or_empty::<u8>(s as *u8, 0, nil);
    //@ close std::slice::slice_alive::<u8>(s as *u8, 0, std::slice::SliceRead(1, nil));
    let _it = s.iter(); //~should_fail
}

// A4: evidence from live memory elsewhere (b) for the freed slice. Pointer mismatch.
unsafe fn a4_other_memory_for_freed(b: &[u8])
//@ req [?f](b as *u8)[..b.len()] |-> ?vs &*& b.len() == 1;
//@ ens true;
{
    let s = freed_slice_ref();
    //@ close [f]std::slice::elems_or_empty::<u8>(b as *u8, 1, vs);
    //@ close std::slice::slice_alive::<u8>(b as *u8, 1, std::slice::SliceRead(f, vs));
    let _it = s.iter(); //~should_fail
}

// A5: evidence for the elements from the second on, for the whole slice. Pointer mismatch (shifted by one).
unsafe fn a5_shifted(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 2 <= s.len();
//@ ens true;
{
    //@ open array::<u8>(s as *u8, s.len(), vs);
    //@ close [f]std::slice::elems_or_empty::<u8>(s as *u8 + 1, s.len() - 1, tail(vs));
    //@ close std::slice::slice_alive::<u8>(s as *u8 + 1, s.len() - 1, std::slice::SliceRead(f, tail(vs)));
    let _it = s.iter(); //~should_fail
}

// A6: evidence for all elements but the last. Length mismatch (too short).
unsafe fn a6_too_short(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 2 <= s.len();
//@ ens true;
{
    //@ array_split(s as *u8, s.len() - 1);
    //@ close [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len() - 1, take(s.len() - 1, vs));
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len() - 1, std::slice::SliceRead(f, take(s.len() - 1, vs)));
    let _it = s.iter(); //~should_fail
}

// A7: the read case with no memory at all, for a slice of length 2: closing the evidence must fail.
unsafe fn a7_forge_read(s: &[u8])
//@ req s.len() == 2;
//@ ens true;
{
    //@ close std::slice::slice_alive::<u8>(s as *u8, 2, std::slice::SliceRead(1, nil)); //~should_fail
    let _it = s.iter();
}

// A8: a zero fraction is not read permission.
unsafe fn a8_zero_fraction(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 1 <= s.len();
//@ ens true;
{
    //@ close [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceRead(0, vs)); //~should_fail
}

// A9: the shared case with the share of another slice (other): its element pointer is not s's.
unsafe fn a9_share_of_other<'a>(s: &'a [u8], other: &'a [u8])
//@ req [_](<[u8]>.share)('a, ?t, other) &*& [?q]lifetime_token('a) &*& s as *u8 != other as *u8;
//@ ens true;
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, other);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, q)); //~should_fail
    let _it = s.iter();
}

// A10: the shared case with the share of a shorter slice at the same address.
unsafe fn a10_share_of_shorter<'a>(s: &'a [u8], short: &'a [u8])
//@ req [_](<[u8]>.share)('a, ?t, short) &*& [?q]lifetime_token('a) &*& s as *u8 == short as *u8 &*& short.len() < s.len();
//@ ens true;
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, short);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, q)); //~should_fail
    let _it = s.iter();
}

// A11: the shared case without a part of the lifetime's token.
unsafe fn a11_share_no_token<'a>(s: &'a [u8])
//@ req [_](<[u8]>.share)('a, ?t, s);
//@ ens true;
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, s);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, 1/2)); //~should_fail
    let _it = s.iter();
}

// A12: write through the read-only path: all of the permission is lent as evidence for iter, and a byte is written
// before it comes back. (The write would be fine after `open`.)
unsafe fn a12_write_while_lent(s: &[u8], p: *mut u8)
//@ req (s as *u8)[..s.len()] |-> ?vs &*& 1 <= s.len() &*& p == s as *u8;
//@ ens true;
{
    //@ close std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceRead(1, vs));
    let _it = s.iter();
    *p = 0; //~should_fail
}

// A12c (control for A12): the same write after the evidence is taken back out.
unsafe fn a12c_write_after_return(s: &[u8], p: *mut u8)
//@ req (s as *u8)[..s.len()] |-> ?vs &*& 1 <= s.len() &*& p == s as *u8;
//@ ens true;
{
    //@ close std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceRead(1, vs));
    let _it = s.iter();
    //@ open std::slice::slice_alive::<u8>(s as *u8, s.len(), _);
    //@ open std::slice::elems_or_empty::<u8>(s as *u8, s.len(), _);
    //@ open array::<u8>(s as *u8, s.len(), _);
    *p = 0;
    //@ leak array::<u8>(_, _, _) &*& *p |-> _;
}

// A13: the evidence comes back with the same key and still holds the permission: giving all of the memory away (as a free
// would) before taking the evidence back out is refused.
unsafe fn give_away(p: *const u8, n: usize)
//@ req p[..n] |-> _;
//@ ens true;
{
    //@ leak p[..n] |-> _;
}

unsafe fn a13_give_away_while_lent(s: &[u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& 1 <= s.len();
//@ ens true;
{
    //@ close std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceRead(1, vs));
    let _it = s.iter();
    give_away(s as *const [u8] as *const u8, s.len()); //~should_fail
}

// A18: aliasing with &mut: half the permission is lent to iter as evidence; a write needs all of it, so `&mut` to the same bytes
// cannot be used while the evidence is out.
unsafe fn a18_mut_alias_while_lent(m: &mut [u8])
//@ req (m as *u8)[..m.len()] |-> ?vs &*& 1 <= m.len();
//@ ens true;
{
    //@ close [1/2]std::slice::elems_or_empty::<u8>(m as *u8, m.len(), vs);
    //@ close std::slice::slice_alive::<u8>(m as *u8, m.len(), std::slice::SliceRead(1/2, vs));
    let p = m as *mut [u8] as *mut u8;
    *p = 1; //~should_fail
}

// A19: provenance: evidence keyed by a pointer with the same address as s but another provenance (a new reference made from
// s's elements) is not evidence for s.
unsafe fn a19_other_provenance(s: &[u8])
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 1 <= s.len();
//@ ens true;
{
    //@ let r = precreate_slice_ref::<u8>(s as *u8, s.len());
    //@ close [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
    //@ close std::slice::slice_alive::<u8>(r, s.len(), std::slice::SliceRead(f, vs)); //~should_fail
}

// A20 (accepted, as on e872d2d1): an empty slice needs no memory, so evidence of length 0 can be made from nothing, also for a
// pointer into freed memory. Not a hole: a `&[T]` of length 0 covers no bytes, so its address need not be in a live allocation.
unsafe fn a20_empty_anywhere_ok(s: &[u8])
//@ req s.len() == 0;
//@ ens true;
{
    //@ close std::slice::elems_or_empty::<u8>(s as *u8, 0, nil);
    //@ close std::slice::slice_alive::<u8>(s as *u8, 0, std::slice::SliceRead(1, nil));
    let _e = s.is_empty();
    //@ open std::slice::slice_alive::<u8>(s as *u8, 0, _);
    //@ open std::slice::elems_or_empty::<u8>(s as *u8, 0, _);
}

// A21: a slice of a zero-sized type with 3 elements: the read case still asks for the 3 (empty) elements, which cannot be made
// from nothing. Refused (conservative: such a slice is valid in Rust at any aligned address).
unsafe fn a21_zst_from_nothing(s: &[()])
//@ req s.len() == 3;
//@ ens true;
{
    //@ close std::slice::slice_alive::<()>(s as *(), 3, std::slice::SliceRead(1, nil)); //~should_fail
}

// A22: the shared case lends a part of the lifetime's token; ending the lifetime needs all of it, so it cannot end while the
// evidence is out.
unsafe fn a22_end_lifetime_while_lent<'a>(s: &'a [u8])
//@ req [_](<[u8]>.share)('a, ?t, s) &*& lifetime_token('a);
//@ ens true;
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, s);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, 1/2));
    let _it = s.iter();
    //@ end_lifetime('a); //~should_fail
}

// A23: element type confusion: n bytes of evidence for a slice of n u16 values at the same address (half the memory).
unsafe fn a23_wrong_element_type(s: &[u16])
//@ req [?f]((s as *u16) as *u8)[..s.len()] |-> ?bs &*& 1 <= s.len();
//@ ens true;
{
    //@ close [f]std::slice::elems_or_empty::<u8>((s as *u16) as *u8, s.len(), bs);
    //@ close std::slice::slice_alive::<u8>((s as *u16) as *u8, s.len(), std::slice::SliceRead(f, bs));
    let _it = s.iter(); //~should_fail
}

// C2 (control): the shared case for a safe caller, as Ch18 and Ch28 do it.
fn c2_shared<'a>(s: &'a [u8]) -> bool {
    //@ assert [_](<[u8]>.share)('a, ?t, s) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, s);
    //@ close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared('a, t, q));
    let e = s.is_empty();
    //@ open std::slice::slice_alive::<u8>(s as *u8, s.len(), _);
    e
}

fn main() {}
