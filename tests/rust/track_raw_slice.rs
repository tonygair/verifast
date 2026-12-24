// verifast_options{ignore_unwind_paths track_raw_ref_mut}

// `&mut *s`, where s is a raw pointer to a slice, with -track_raw_ref_mut or -track_ref_mut (G235). The new slice is a new pointer, and the elements
// move to it until the proof ends it, as for slice::from_raw_parts_mut (from_raw_parts_mut.rs). Each bad_ fn is undefined behavior, or claims
// something that is false, and is refused. The ok_ fn next to it differs only in that, and is accepted. The last part has known gaps.

use std::ptr::slice_from_raw_parts_mut;

unsafe fn fill(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> ?ws;
{
    let s = s as *mut [u8];
    let n = s.len();
    let q = s as *mut u8;
    if 0 < n {
        //@ open array::<u8>(q, n, _);
        *q = 7;
        //@ close array::<u8>(q, n, _);
    }
}

// ---- The raw pointer and the new slice

unsafe fn ok_old_after_end(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& 0 < s.len();
//@ ens (s as *u8)[..s.len()] |-> ?ws;
{
    let x = s as *mut u8;
    let a = &mut *s;
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, x, s.len());
    //@ open array::<u8>(x, s.len(), _);
    *x = 9;
    //@ close array::<u8>(x, s.len(), _);
}

unsafe fn bad_old_before_end(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& 0 < s.len();
//@ ens true;
{
    let x = s as *mut u8;
    let a = &mut *s;
    //@ open array::<u8>(a as *u8, s.len(), _);
    *x = 9; //~should_fail
    //@ close array::<u8>(a as *u8, s.len(), _);
    fill(a);
    std::process::abort();
}

unsafe fn bad_new_after_end(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& 0 < s.len();
//@ ens true;
{
    let x = s as *mut u8;
    let a = &mut *s;
    //@ end_slice_mut::<u8>(a as *u8, x, s.len());
    //@ open array::<u8>(x, s.len(), _);
    *x = 9;
    //@ close array::<u8>(x, s.len(), _);
    fill(a); //~should_fail
    std::process::abort();
}

unsafe fn ok_twice(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..s.len()] |-> ?ws;
{
    let a = &mut *s;
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, s as *u8, s.len());
    let b = &mut *s;
    fill(b);
    //@ end_slice_mut::<u8>(b as *u8, s as *u8, s.len());
}

unsafe fn bad_twice(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& 0 < s.len();
//@ ens true;
{
    let a = &mut *s;
    let b = &mut *s; //~should_fail
    fill(b);
    fill(a);
    std::process::abort();
}

unsafe fn ok_no_overlap(x: *mut u8)
//@ req x[..3] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true &*& slice_ptr_valid::<u8>(x + 2, 1) == true;
//@ ens x[..3] |-> ?ws;
{
    //@ array_split::<u8>(x, 2);
    let a = &mut *slice_from_raw_parts_mut(x, 2);
    //@ points_to_limits_of_rest(x);
    let b = &mut *slice_from_raw_parts_mut(x.add(2), 1);
    fill(b);
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, x, 2);
    //@ end_slice_mut::<u8>(b as *u8, x + 2, 1);
    //@ array_join::<u8>(x);
}

/*@
lem points_to_limits_of_rest(x: *u8)
    req array::<u8>(x + 2, 1, ?vs);
    ens array::<u8>(x + 2, 1, vs) &*& pointer_within_limits(x + 2) == true;
{
    open array::<u8>(x + 2, 1, vs);
    points_to_limits::<u8>(x + 2);
    close array::<u8>(x + 2, 1, vs);
}
@*/

unsafe fn bad_overlap(x: *mut u8)
//@ req x[..3] |-> ?vs &*& slice_ptr_valid::<u8>(x, 2) == true &*& slice_ptr_valid::<u8>(x + 1, 2) == true &*& pointer_within_limits(x + 1) == true;
//@ ens true;
{
    //@ array_split::<u8>(x, 2);
    let a = &mut *slice_from_raw_parts_mut(x, 2);
    let b = &mut *slice_from_raw_parts_mut(x.add(1), 2); //~should_fail
    fill(b);
    fill(a);
    std::process::abort();
}

// ---- One element ends before the others

unsafe fn ok_rest_after_one_ended(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& s.len() == 2;
//@ ens true;
{
    let x = s as *mut u8;
    let a = &mut *s;
    let q = a as *mut [u8] as *mut u8;
    //@ open slice_mut_ends::<u8>(q, x, 2);
    //@ open array::<u8>(q, 2, _);
    //@ end_ref_mut::<u8>(q);
    *x = 9;
    //@ open array::<u8>(q + 1, 1, _);
    *q.add(1) = 1;
    std::process::abort();
}

unsafe fn bad_whole_after_one_ended(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& s.len() == 2;
//@ ens true;
{
    let x = s as *mut u8;
    let a = &mut *s;
    let q = a as *mut [u8] as *mut u8;
    //@ open slice_mut_ends::<u8>(q, x, 2);
    //@ open array::<u8>(q, 2, _);
    //@ end_ref_mut::<u8>(q);
    *x = 9;
    fill(a); //~should_fail
    std::process::abort();
}

// ---- The new pointer has the same address, but it is not the same pointer

unsafe fn ok_same_address(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    let a = &mut *s;
    //@ assert a as *u8 as usize == s as *u8 as usize &*& a.len() == s.len();
    std::process::abort();
}

unsafe fn bad_same_pointer(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    let a = &mut *s;
    //@ assert a as *u8 == s as *u8; //~should_fail
    std::process::abort();
}

// ---- The pointer has to be valid, also for an empty slice, and the elements have to be there

unsafe fn ok_aligned(x: *mut u16)
//@ req x[..0] |-> ?vs &*& x as usize != 0 &*& x as usize % std::mem::align_of::<u16>() == 0;
//@ ens x[..0] |-> vs;
{
    let a = &mut *slice_from_raw_parts_mut(x, 0);
    //@ end_slice_mut::<u16>(a as *u16, x, 0);
}

unsafe fn bad_misaligned(x: *mut u16)
//@ req x[..0] |-> ?vs &*& x as usize != 0 &*& x as usize % std::mem::align_of::<u16>() == 1;
//@ ens true;
{
    let a = &mut *slice_from_raw_parts_mut(x, 0); //~should_fail
    std::process::abort();
}

unsafe fn bad_empty_null(x: *mut u16)
//@ req x[..0] |-> ?vs &*& x as usize == 0 &*& x as usize % std::mem::align_of::<u16>() == 0;
//@ ens true;
{
    let a = &mut *slice_from_raw_parts_mut(x, 0); //~should_fail
    std::process::abort();
}

unsafe fn bad_no_memory(s: *mut [u8])
//@ req slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& s.len() == 1;
//@ ens true;
{
    let a = &mut *s; //~should_fail
    std::process::abort();
}

unsafe fn ok_empty_twice(x: *mut u8)
//@ req x[..0] |-> ?vs &*& slice_ptr_valid::<u8>(x, 0) == true;
//@ ens true;
{
    let a = &mut *slice_from_raw_parts_mut(x, 0);
    //@ close array::<u8>(x, 0, nil);
    let b = &mut *slice_from_raw_parts_mut(x, 0);
    fill(b);
    fill(a);
    std::process::abort();
}

unsafe fn bad_false<T>(s: *mut [T])
//@ req (s as *T)[..s.len()] |-> ?vs &*& slice_ptr_valid::<T>(s as *T, s.len()) == true;
//@ ens false; //~should_fail
{
    let a = &mut *s;
    //@ end_slice_mut::<T>(a as *T, s as *T, s.len());
    //@ leak array::<T>(_, _, _);
}

unsafe fn bad_zero_sized_false(x: *mut ())
//@ req x[..2] |-> ?vs &*& slice_ptr_valid::<()>(x, 2) == true;
//@ ens false; //~should_fail
{
    let a = &mut *slice_from_raw_parts_mut(x, 2);
    //@ open slice_mut_ends::<()>(a as *(), x, 2);
    //@ open slice_mut_ends::<()>(a as *() + 1, x + 1, 1);
    //@ open slice_mut_ends::<()>(a as *() + 2, x + 2, 0);
    //@ leak ref_mut_end_token::<()>(_, _) &*& ref_mut_end_token::<()>(_, _) &*& array::<()>(_, _, _);
}

// ---- slice::from_raw_parts_mut, with the body that it has in core: its contract follows

unsafe fn from_raw_parts_mut<'a, T>(data: *mut T, len: usize) -> &'a mut [T]
//@ req data[..len] |-> ?vs &*& slice_ptr_valid::<T>(data, len) == true;
/*@
ens (result as *T)[..len] |-> vs &*& result.len() == len &*& slice_mut_ends::<T>(result as *T, data, len) &*&
    (result as *T as pointer).address == (data as pointer).address;
@*/
{
    &mut *slice_from_raw_parts_mut(data, len)
}

// ---- Lent for a lifetime, or given back: the form of flt2dec's format_shortest. After None, the raw pointer can be used again.

unsafe fn opt<'a, T: 'a>(b: &'a mut [T], c: bool) -> Option<&'a mut [T]>
/*@
req thread_token(?t) &*& slice_mut_ends::<T>(b as *T, ?x, b.len()) &*& close_full_borrow_token_strong_('a, slice_elems_fbc::<T>(t, x, b.len()), ?q) &*&
    (b as *T)[..b.len()] |-> ?vs &*& foreach(vs, own::<T>(t));
@*/
/*@
ens thread_token(t) &*& match result {
    Option::None => slice_mut_ends::<T>(b as *T, x, b.len()) &*& close_full_borrow_token_strong_('a, slice_elems_fbc::<T>(t, x, b.len()), q) &*&
        (b as *T)[..b.len()] |-> ?ws &*& foreach(ws, own::<T>(t)),
    Option::Some(r) => [q]lifetime_token('a) &*& full_borrow('a, slice_elems_fbc::<T>(t, r as *T, b.len()))
};
@*/
{
    if c {
        None
    } else {
        //@ lend_slice_end::<'a, T>(t, x, b as *T, b.len());
        Some(b)
    }
}

unsafe fn ok_again_after_none<'a, T: 'a>(s: *mut [T], c: bool)
/*@
req thread_token(?t) &*& full_borrow('a, slice_elems_fbc::<T>(t, s as *T, s.len())) &*& [?q]lifetime_token('a) &*&
    slice_ptr_valid::<T>(s as *T, s.len()) == true;
@*/
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ lend_slice_begin::<'a, T>(t, s as *T, s.len());
    let b = &mut *s;
    match opt/*@::<'a, T>@*/(b, c) {
        Some(r) => {
            //@ leak full_borrow('a, _);
        }
        None => {
            //@ end_slice_mut::<T>(b as *T, s as *T, s.len());
            let b2 = &mut *s;
            //@ lend_slice_end::<'a, T>(t, s as *T, b2 as *T, s.len());
            //@ leak full_borrow('a, _);
        }
    }
}

unsafe fn bad_again_after_some<'a>(s: *mut [u8], c: bool)
/*@
req thread_token(?t) &*& full_borrow('a, slice_elems_fbc::<u8>(t, s as *u8, s.len())) &*& [?q]lifetime_token('a) &*&
    slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& 0 < s.len();
@*/
//@ ens true;
{
    //@ lend_slice_begin::<'a, u8>(t, s as *u8, s.len());
    let b = &mut *s;
    match opt/*@::<'a, u8>@*/(b, c) {
        Some(r) => {
            let b2 = &mut *s; //~should_fail
            fill(b2);
            fill(r);
            std::process::abort();
        }
        None => std::process::abort(),
    }
}

// ---- The form of slice::ChunksMut::next: the iterator holds a raw slice. It is split, one part is returned as a `&'a mut [T]`, and the iterator keeps
// the rest.

struct Chunks<T> { v: *mut [T], size: usize }

/*@

// The mutable borrow of the n elements at p, with what is needed to make slices of them.
pred part<'a, T>(t: thread_id_t, p: *T, n: usize) =
    pointer_within_limits(p) == true &*& slice_ptr_valid::<T>(p, n) == true &*& 0 <= n &*& full_borrow('a, slice_elems_fbc::<T>(t, p, n));

// That p + i is aligned follows from the rest, but the proof needs some arithmetic that has nothing to do with this test.
lem part_split<'a, T>(p: *T, i: usize)
    nonghost_callers_only
    req part::<'a, T>(?t, p, ?n) &*& 0 <= i &*& i <= n &*& (p + i) as usize % std::mem::align_of::<T>() == 0;
    ens part::<'a, T>(t, p, i) &*& part::<'a, T>(t, p + i, n - i) &*& pointer_within_limits(p + i) == true &*&
        0 <= i * std::mem::size_of::<T>() &*& i * std::mem::size_of::<T>() <= isize::MAX;
{
    open part::<'a, T>(t, p, n);
    let s = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, i, s);
    mul_mono_l(i, n, s);
    mul_mono_l(n - i, n, s);
    mul_mono_l(0, n - i, s);
    produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, p, n), sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)))() {
        open slice_elems_fbc::<T>(t, p, n)();
        assert array::<T>(p, n, ?vs);
        array_split(p, i);
        foreach_split(vs, own::<T>(t), i);
        close slice_elems_fbc::<T>(t, p, i)();
        close slice_elems_fbc::<T>(t, p + i, n - i)();
        close sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i))();
    } {
        produce_lem_ptr_chunk implies(sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)), slice_elems_fbc::<T>(t, p, n))() {
            open sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i))();
            open slice_elems_fbc::<T>(t, p, i)();
            assert array::<T>(p, i, ?vs1) &*& foreach(vs1, own::<T>(t));
            open slice_elems_fbc::<T>(t, p + i, n - i)();
            assert array::<T>(p + i, n - i, ?vs2) &*& foreach(vs2, own::<T>(t));
            array_join(p);
            foreach_append(vs1, vs2);
            close slice_elems_fbc::<T>(t, p, n)();
        } {
            full_borrow_implies('a, slice_elems_fbc::<T>(t, p, n), sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)));
        }
    }
    full_borrow_split('a, slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i));
    close part::<'a, T>(t, p, i);
    close part::<'a, T>(t, p + i, n - i);
}

@*/

unsafe fn split_at<T>(v: *mut [T], mid: usize) -> (*mut [T], *mut [T])
/*@
req mid <= v.len() &*& pointer_within_limits(v as *T) == true &*& pointer_within_limits(v as *T + mid) == true &*&
    mid * std::mem::size_of::<T>() <= isize::MAX;
@*/
//@ ens result.0 as *T == v as *T &*& result.0.len() == mid &*& result.1 as *T == v as *T + mid &*& result.1.len() == v.len() - mid;
{
    let p = v as *mut T;
    let n = v.len();
    //@ produce_limits(n);
    //@ produce_limits(mid);
    (slice_from_raw_parts_mut(p, mid), slice_from_raw_parts_mut(p.add(mid), n - mid))
}

unsafe fn ok_next<'a, T: 'a>(c: *mut Chunks<T>) -> &'a mut [T]
/*@
req thread_token(?t) &*& [?q]lifetime_token('a) &*& (*c).v |-> ?v &*& (*c).size |-> ?size &*& part::<'a, T>(t, v as *T, v.len()) &*&
    0 <= size &*& size <= v.len() &*& (v as *T + size) as usize % std::mem::align_of::<T>() == 0;
@*/
/*@
ens thread_token(t) &*& [q]lifetime_token('a) &*& (*c).v |-> ?v1 &*& (*c).size |-> size &*& part::<'a, T>(t, v1 as *T, v1.len()) &*&
    v1.len() == v.len() - size &*& result.len() == size &*& full_borrow('a, slice_elems_fbc::<T>(t, result as *T, size));
@*/
{
    //@ part_split::<'a, T>(v as *T, size);
    //@ open part::<'a, T>(t, v as *T, size);
    let (head, tail) = split_at((*c).v, (*c).size);
    (*c).v = tail;
    //@ lend_slice_begin::<'a, T>(t, v as *T, size);
    let r = &mut *head;
    //@ lend_slice_end::<'a, T>(t, v as *T, r as *T, size);
    r
}

// The iterator keeps all of it, so the next call returns the same elements again.
unsafe fn bad_next_keeps_all<'a, T: 'a>(c: *mut Chunks<T>) -> &'a mut [T]
/*@
req thread_token(?t) &*& [?q]lifetime_token('a) &*& (*c).v |-> ?v &*& (*c).size |-> ?size &*& part::<'a, T>(t, v as *T, v.len()) &*&
    0 < size &*& size <= v.len() &*& (v as *T + size) as usize % std::mem::align_of::<T>() == 0;
@*/
/*@
ens thread_token(t) &*& [q]lifetime_token('a) &*& (*c).v |-> ?v1 &*& (*c).size |-> size &*& part::<'a, T>(t, v1 as *T, v1.len()) &*& //~should_fail
    result.len() == size &*& full_borrow('a, slice_elems_fbc::<T>(t, result as *T, size));
@*/
{
    //@ part_split::<'a, T>(v as *T, size);
    //@ open part::<'a, T>(t, v as *T, size);
    let (head, tail) = split_at((*c).v, (*c).size);
    //@ lend_slice_begin::<'a, T>(t, v as *T, size);
    let r = &mut *head;
    //@ lend_slice_end::<'a, T>(t, v as *T, r as *T, size);
    r
}

// The same part twice.
unsafe fn bad_next_head_twice<'a>(c: *mut Chunks<u8>)
/*@
req thread_token(?t) &*& [?q]lifetime_token('a) &*& (*c).v |-> ?v &*& (*c).size |-> ?size &*& part::<'a, u8>(t, v as *u8, v.len()) &*&
    0 < size &*& size <= v.len() &*& (v as *u8 + size) as usize % std::mem::align_of::<u8>() == 0;
@*/
//@ ens true;
{
    //@ part_split::<'a, u8>(v as *u8, size);
    //@ open part::<'a, u8>(t, v as *u8, size);
    let (head, tail) = split_at((*c).v, (*c).size);
    //@ lend_slice_begin::<'a, u8>(t, v as *u8, size);
    let r = &mut *head;
    //@ lend_slice_end::<'a, u8>(t, v as *u8, r as *u8, size);
    let r2 = &mut *head; //~should_fail
    fill(r2);
    fill(r);
    std::process::abort();
}

// ---- A raw slice in a field

struct Raw { v: *mut [u8] }

unsafe fn ok_field(c: &mut Raw)
//@ req (*c).v |-> ?v &*& (v as *u8)[..v.len()] |-> ?vs &*& slice_ptr_valid::<u8>(v as *u8, v.len()) == true;
//@ ens (*c).v |-> v &*& (v as *u8)[..v.len()] |-> ?ws;
{
    let a = &mut *c.v;
    fill(a);
    //@ end_slice_mut::<u8>(a as *u8, v as *u8, v.len());
}

unsafe fn bad_field_twice(c: &mut Raw)
//@ req (*c).v |-> ?v &*& (v as *u8)[..v.len()] |-> ?vs &*& slice_ptr_valid::<u8>(v as *u8, v.len()) == true &*& 0 < v.len();
//@ ens true;
{
    let a = &mut *c.v;
    let b = &mut *c.v; //~should_fail
    fill(b);
    fill(a);
    std::process::abort();
}

// ---- Not followed: the last dereference is of a reference, also if that one is reached through a raw pointer; str. So these need no permission.

struct Holder<'a> { r: &'a mut [u8] }

// Harmless.
unsafe fn ok_from_ref(a: &mut [u8])
//@ req true;
//@ ens true;
{
    let b = &mut *a;
}

// Known gaps. These are undefined behavior, and VeriFast accepts them.

unsafe fn gap_borrowed_after_end(s: *mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& 0 < s.len();
//@ ens (s as *u8)[..s.len()] |-> ?ws;
{
    let x = s as *mut u8;
    let a = &mut *s;
    //@ end_slice_mut::<u8>(a as *u8, x, s.len());
    //@ open array::<u8>(x, s.len(), _);
    *x = 9;
    //@ close array::<u8>(x, s.len(), _);
    let b = &mut *a;
}

unsafe fn gap_ref_behind_raw<'a>(h: *mut Holder<'a>)
//@ req (*h).r |-> ?r &*& (r as *u8)[..r.len()] |-> ?vs &*& r.len() == 1 &*& slice_ptr_valid::<u8>(r as *u8, 1) == true;
//@ ens true;
{
    // rawderef-ref (2026-12-24): each `&mut` here now needs the elements and a valid slice pointer (check_slice_ref_mut_raw); the overlap is the gap.
    let a = &mut *(*h).r;
    let b = &mut *(*h).r;
    fill(b);
    fill(a);
    std::process::abort();
}

unsafe fn gap_str(s: *mut str)
//@ req (s as *u8)[..s.len()] |-> ?bs &*& (0 < s.len() || s as *u8 as usize != 0);
//@ ens true;
{
    // rawderef-ref (2026-12-24): with `req true`, the first `&mut *s` is now refused (check_str_ref_mut_raw); the overlap is the gap.
    let a = &mut *s;
    let b = &mut *s;
    std::process::abort();
}

fn main() {}
