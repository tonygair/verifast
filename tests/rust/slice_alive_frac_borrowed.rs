// What `[T]::iter`, `[T]::is_empty` (SliceShared) and the methods of slice::Iter (OwnerAccess) ask for besides the share: a borrow
// for the lifetime of the memory of each element (std::slice::elems_frac_borrowed). For the simple types the share is such a
// borrow (simple_share); these proofs show how a caller gets it for u16 and for [u8; 2] (for u8, std/lib.rsspec proves it:
// elems_frac_borrowed_from_share_u8). A type with an UnsafeCell, used honestly, has its memory read directly (SliceRead, ReadAccess).
#![allow(dead_code)]
use std::cell::UnsafeCell;

/*@

lem efb_from_array_share_u16(k: lifetime_t, t: thread_id_t, p: *u16, n: usize)
    req [_]array_share::<u16>(k, t, p, n);
    ens [_]std::slice::elems_frac_borrowed::<u16>(k, p, n);
{
    open array_share::<u16>(k, t, p, n);
    if n <= 0 {
        close std::slice::elems_frac_borrowed::<u16>(k, p, n);
        leak std::slice::elems_frac_borrowed::<u16>(k, p, n);
    } else {
        efb_from_array_share_u16(k, t, p + 1, n - 1);
        open u16_share(k, t, p);
        produce_lem_ptr_chunk implies_frac(u16_full_borrow_content(t, p), std::slice::elem_memory::<u16>(p))() {
            open [?f]u16_full_borrow_content(t, p)();
            close [f]std::slice::elem_memory::<u16>(p)();
        } {
            produce_lem_ptr_chunk implies_frac(std::slice::elem_memory::<u16>(p), u16_full_borrow_content(t, p))() {
                open [?f]std::slice::elem_memory::<u16>(p)();
                close [f]u16_full_borrow_content(t, p)();
            } {
                frac_borrow_implies(k, u16_full_borrow_content(t, p), std::slice::elem_memory::<u16>(p));
            }
        }
        close std::slice::elems_frac_borrowed::<u16>(k, p, n);
        leak std::slice::elems_frac_borrowed::<u16>(k, p, n);
    }
}

lem efb_from_share_u16(k: lifetime_t, t: thread_id_t, s: *[u16])
    req [_](<[u16]>.share)(k, t, s);
    ens [_]std::slice::elems_frac_borrowed::<u16>(k, s as *u16, s.len());
{
    open slice_share::<u16>()(k, t, s);
    efb_from_array_share_u16(k, t, s as *u16, s.len());
}

// The memory of one [u8; 2] at c, from that of its two bytes.
lem efb_pair(k: lifetime_t, c: *[u8; 2])
    req [_]frac_borrow(k, std::slice::elem_memory::<u8>(c as *u8)) &*& [_]frac_borrow(k, std::slice::elem_memory::<u8>(c as *u8 + 1));
    ens [_]frac_borrow(k, std::slice::elem_memory::<[u8; 2]>(c));
{
    let p = c as *u8;
    frac_borrow_sep(k, std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1));
    produce_lem_ptr_chunk implies_frac(sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1)), std::slice::elem_memory::<[u8; 2]>(c))() {
        open [?f]sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1))();
        open [f]std::slice::elem_memory::<u8>(p)();
        open [f]std::slice::elem_memory::<u8>(p + 1)();
        assert [f](*p |-> ?a) &*& [f](*(p + 1) |-> ?b);
        points_to_limits(p);
        points_to_limits(p + 1);
        close [f]array::<u8>(p + 2, 0, nil);
        close [f]array::<u8>(p + 1, 1, cons(b, nil));
        close [f]array::<u8>(p, 2, cons(a, cons(b, nil)));
        array_to_Array(c);
        close [f]std::slice::elem_memory::<[u8; 2]>(c)();
    } {
        produce_lem_ptr_chunk implies_frac(std::slice::elem_memory::<[u8; 2]>(c), sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1)))() {
            open [?f]std::slice::elem_memory::<[u8; 2]>(c)();
            Array_to_array(c);
            open [f]array::<u8>(p, _, _);
            open [f]array::<u8>(p + 1, _, _);
            open [f]array::<u8>(p + 2, _, _);
            close [f]std::slice::elem_memory::<u8>(p)();
            close [f]std::slice::elem_memory::<u8>(p + 1)();
            close [f]sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1))();
        } {
            frac_borrow_implies(k, sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1)), std::slice::elem_memory::<[u8; 2]>(c));
        }
    }
}

// The pointer to the next element, computed as std/lib.rsspec computes it for a T (`p + 1`).
fix next_ptr<T>(p: *T) -> *T { p + 1 }

lem efb_cons<T>(k: lifetime_t, p: *T, n: usize)
    req [_]frac_borrow(k, std::slice::elem_memory::<T>(p)) &*& [_]std::slice::elems_frac_borrowed::<T>(k, next_ptr::<T>(p), n - 1) &*& 0 < n;
    ens [_]std::slice::elems_frac_borrowed::<T>(k, p, n);
{
    close std::slice::elems_frac_borrowed::<T>(k, p, n);
    leak std::slice::elems_frac_borrowed::<T>(k, p, n);
}

// The size of [u8; 2] as a type parameter (size_of_tparam), from two bytes in memory (G83: size_of_array_in_memory).
lem size_of_u8_2(p: *u8)
    req [?f]p[..2] |-> ?vs;
    ens [f]p[..2] |-> vs &*& size_of_tparam::<[u8; 2]>() == 2;
{
    array_to_Array(p as *[u8; 2]);
    size_of_array_in_memory::<u8, 2>(p as *[u8; 2]);
    Array_to_array(p as *[u8; 2]);
}

// n elements of [u8; 2] at c, from the memory of the 2 * n bytes there.
lem efb_pairs(k: lifetime_t, c: *[u8; 2], n: usize)
    req [_]std::slice::elems_frac_borrowed::<u8>(k, c as *u8, 2 * n) &*& 0 <= n &*& (n <= 0 || size_of_tparam::<[u8; 2]>() == 2);
    ens [_]std::slice::elems_frac_borrowed::<[u8; 2]>(k, c, n);
{
    if n <= 0 {
        close std::slice::elems_frac_borrowed::<[u8; 2]>(k, c, n);
        leak std::slice::elems_frac_borrowed::<[u8; 2]>(k, c, n);
    } else {
        open std::slice::elems_frac_borrowed::<u8>(k, c as *u8, 2 * n);
        assert [_]std::slice::elems_frac_borrowed::<u8>(k, ?p1, ?m1);
        assert m1 == 2 * n - 1 &*& 0 < m1;
        open std::slice::elems_frac_borrowed::<u8>(k, p1, m1);
        assert [_]std::slice::elems_frac_borrowed::<u8>(k, ?p2, 2 * n - 2);
        assert p2 == next_ptr::<[u8; 2]>(c) as *u8;
        efb_pairs(k, next_ptr::<[u8; 2]>(c), n - 1);
        efb_pair(k, c);
        efb_cons::<[u8; 2]>(k, c, n);
    }
}

@*/

// P1: u16, as a safe function does it: iter, then next with the owned iterator.
fn first_u16<'a>(v: &'a [u16]) -> bool {
    //@ assert thread_token(?t) &*& [?q]lifetime_token('a);
    //@ efb_from_share_u16('a, t, v);
    //@ close std::slice::slice_alive::<u16>(v as *u16, v.len(), std::slice::SliceShared('a, t, q/2));
    let mut it = v.iter/*@::<u16, 'a>@*/();
    //@ open std::slice::slice_alive::<u16>(v as *u16, v.len(), _);
    //@ std::slice::iter_own_from_share::<'a, u16>(it);
    //@ let i = it;
    //@ std::slice::lend_iter_elems::<'a, u16>(i);
    //@ assert std::slice::iter_elems_lent::<u16>('a, t, ?ql, _, _);
    //@ close std::slice::elems_alive::<u16>(i.as_slice() as *u16, i.as_slice().len(), std::slice::OwnerAccess('a, t, ql));
    let r = it.next();
    //@ open std::slice::elems_alive::<u16>(_, _, _);
    //@ std::slice::return_iter_elems::<'a, u16>(it, i.as_slice().len() - it.as_slice().len());
    //@ leak <std::slice::Iter<'a, u16>>.own(_, _);
    r.is_some()
}

// P2: [u8; 2], whose memory is that of its two bytes, from the u8 share of the bytes (as Challenge 10's from_utf16le does). The
// size of [u8; 2] is shown once, with two bytes that the caller can read.
unsafe fn pairs<'a>(b: &'a [u8], c: &'a [[u8; 2]]) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, b) &*& [_](<[[u8; 2]]>.share)('a, t, c) &*& c as *[u8; 2] as *u8 == b as *u8 &*& 2 * c.len() == b.len() &*& [?f](b as *u8)[..2] |-> ?two;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [f](b as *u8)[..2] |-> two;
{
    //@ size_of_u8_2(b as *u8);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, b);
    //@ std::slice::slice_share_length_nonneg::<[u8; 2]>('a, t, c);
    //@ efb_pairs('a, c as *[u8; 2], c.len());
    //@ close std::slice::slice_alive::<[u8; 2]>(c as *[u8; 2], c.len(), std::slice::SliceShared('a, t, q/2));
    let e = c.is_empty();
    //@ open std::slice::slice_alive::<[u8; 2]>(c as *[u8; 2], c.len(), _);
    e
}

// P3: a type with an UnsafeCell, used honestly: the caller can read the elements (SliceRead, then ReadAccess).
pub struct K { v: UnsafeCell<u64> }

unsafe fn read_k<'a>(s: &'a [K]) -> bool
//@ req [?f](s as *K)[..s.len()] |-> ?vs &*& 0 < f &*& 1 <= s.len();
//@ ens [f](s as *K)[..s.len()] |-> vs;
{
    //@ close [f]std::slice::elems_or_empty::<K>(s as *K, s.len(), vs);
    //@ close std::slice::slice_alive::<K>(s as *K, s.len(), std::slice::SliceRead(f, vs));
    let mut it = s.iter();
    //@ open std::slice::slice_alive::<K>(s as *K, s.len(), _);
    //@ open [f]std::slice::elems_or_empty::<K>(s as *K, s.len(), vs);
    //@ close std::slice::elems_alive::<K>(s as *K, s.len(), std::slice::ReadAccess(f, vs));
    let r = it.next();
    //@ open std::slice::elems_alive::<K>(s as *K, s.len(), _);
    r.is_some()
}

// P4: any T, also with an UnsafeCell, when the caller shows that the memory is borrowed.
unsafe fn any_t<'a, T>(s: &'a [T]) -> bool
//@ req [?q]lifetime_token('a) &*& [_](<[T]>.share)('a, ?t, s) &*& [_]std::slice::elems_frac_borrowed::<T>('a, s as *T, s.len());
//@ ens [q]lifetime_token('a);
{
    //@ close std::slice::slice_alive::<T>(s as *T, s.len(), std::slice::SliceShared('a, t, q));
    let e = s.is_empty();
    //@ open std::slice::slice_alive::<T>(s as *T, s.len(), _);
    e
}

fn main() {}
