// `&s[..n]` and `&s[i..]` ask for std::slice::whole_slice on the slice's element pointer and length (Ch28, 2026-12-17), not on the
// slice value, so ghost code can show it for a slice that exists only inside one expression: here `&m[..1]` on a `&mut [u8]`,
// where Rust first makes a new shared slice from m (create_slice_ref), as in Ch28's `parts[..n].assume_init_ref()`.
// Reference creation is checked (no -ignore_ref_creation).

// The new slice's elements are at r, the pointer set up by precreate_slice_ref: whole_slice is shown for (r, 1) before the
// statement.
unsafe fn reborrow_index(m: &mut [u8]) -> usize
//@ req (m as *u8)[..m.len()] |-> ?vs &*& m.len() == 1 &*& slice_ptr_valid::<u8>(m as *u8, 1) == true;
//@ ens true;
{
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
    //@ assert [1/2](*r |-> ?v);
    //@ close [1/2]array::<u8>(r + 1, 0, nil);
    //@ close [1/2]array::<u8>(r, 1, cons(v, nil));
    //@ close [1/2]std::slice::elems_or_empty::<u8>(r, 1, cons(v, nil));
    //@ close std::slice::whole_slice::<u8>(r, 1, std::slice::ReadPart(1/2, cons(v, nil)));
    let x = &m[..1];
    let n = x.len();
    //@ leak [_]array::<u8>(_, _, _) &*& [_]array::<u8>(_, _, _) &*& slice_ref_initialized::<u8>(_, _) &*& ref_readonly_end_token::<u8>(_, _, _);
    //@ leak [_]points_to::<u8>(_, _);
    n
}

// The same, with whole_slice shown for the elements of m itself: they are at the address of the new slice, but the new slice's
// element pointer is r, which has another provenance. Refused at the index.
unsafe fn reborrow_index_wrong_pointer(m: &mut [u8]) -> usize
//@ req (m as *u8)[..m.len()] |-> ?vs &*& m.len() == 1 &*& slice_ptr_valid::<u8>(m as *u8, 1) == true;
//@ ens true;
{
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
    //@ assert [1/2](*q |-> ?v);
    //@ close [1/2]array::<u8>(q + 1, 0, nil);
    //@ close [1/2]array::<u8>(q, 1, cons(v, nil));
    //@ close [1/2]std::slice::elems_or_empty::<u8>(q, 1, cons(v, nil));
    //@ close std::slice::whole_slice::<u8>(q, 1, std::slice::ReadPart(1/2, cons(v, nil)));
    let x = &m[..1]; //~should_fail
    x.len()
}

// whole_slice of a different length than the slice's: refused at the index.
unsafe fn index_wrong_length(s: &[u8], n: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& 2 <= s.len();
//@ ens true;
{
    //@ array_split(s as *u8, s.len() - 1);
    //@ close [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len() - 1, take(s.len() - 1, vs));
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len() - 1, std::slice::ReadPart(f, take(s.len() - 1, vs)));
    let r = &s[..1]; //~should_fail
    r.len()
}

// The shared case needs the share of a slice with the same element pointer: the share of another slice is refused at the close.
unsafe fn shared_part_of_other<'a>(s: &'a [u8], other: &'a [u8])
//@ req thread_token(?t) &*& [_](<[u8]>.share)('a, t, other) &*& [?q]lifetime_token('a) &*& s as *u8 != other as *u8;
//@ ens true;
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::SharedPart('a, t, q)); //~should_fail
    let _r = &s[..1];
}

// The shared case, as a safe caller has it: verifies.
unsafe fn shared_part<'a>(s: &'a [u8]) -> usize
//@ req thread_token(?t) &*& [_](<[u8]>.share)('a, t, s) &*& [?q]lifetime_token('a) &*& 1 <= s.len();
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::SharedPart('a, t, q));
    let r = &s[1..];
    r.len()
}

// The Ch28 shape `s[..n].iter()`: the index result exists only inside the expression. Both pieces of evidence are keyed by an
// element pointer and a length, shown before the statement; iter's comes back, and is opened after it.
unsafe fn index_then_iter(s: &[u8], n: usize)
//@ req [?f](s as *u8)[..s.len()] |-> ?vs &*& [?g](s as *u8)[..n] |-> ?ws &*& 0 < n &*& n <= s.len();
//@ ens [f](s as *u8)[..n] |-> take(n, vs) &*& [f](s as *u8 + n)[..s.len() - n] |-> drop(n, vs) &*& [g](s as *u8)[..n] |-> ws;
//@ on_unwind_ens false;
{
    //@ close [f]std::slice::elems_or_empty::<u8>(s as *u8, s.len(), vs);
    //@ close std::slice::whole_slice::<u8>(s as *u8, s.len(), std::slice::ReadPart(f, vs));
    //@ close [g]std::slice::elems_or_empty::<u8>(s as *u8, n, ws);
    //@ close std::slice::slice_alive::<u8>(s as *u8, n, std::slice::SliceRead(g, ws));
    let _it = s[..n].iter();
    //@ open std::slice::slice_alive::<u8>(s as *u8, n, _);
    //@ open std::slice::elems_or_empty::<u8>(s as *u8, n, _);
}

fn main() {}
