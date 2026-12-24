// verifast_options{ignore_unwind_paths}
#![feature(iter_advance_by)]
#![feature(trusted_random_access)]

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

/*@
// G338: `[T]::iter` and `[T]::is_empty` ask for the elements. Half of a read permission, lent in the form they ask for, and back.
lem lend_elems_or_empty<T>(p: *T, n: i32)
    req [?f]p[..n] |-> ?vs;
    ens [f/2]p[..n] |-> vs &*& [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
{
    match vs { nil => {} cons(v0, vs0) => {} }
    close [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
}

lem return_elems_or_empty<T>(p: *T, n: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, n, ?vs) &*& [?g]p[..n] |-> vs;
    ens [f + g]p[..n] |-> vs;
{
    open std::slice::elems_or_empty::<T>(p, n, vs);
    if n == 0 { close [f]array::<T>(p, 0, nil); }
}

// The same, as the evidence that the slice is alive (std::slice::slice_alive).
lem lend_slice_alive<T>(l: *[T])
    req [?f](l as *T)[..l.len()] |-> ?vs;
    ens [f/2](l as *T)[..l.len()] |-> vs &*& std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f/2, vs));
{
    lend_elems_or_empty(l as *T, l.len());
    close std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f/2, vs));
}

lem return_slice_alive<T>(l: *[T])
    req std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(?f, ?vs)) &*& [?g](l as *T)[..l.len()] |-> vs;
    ens [f + g](l as *T)[..l.len()] |-> vs;
{
    open std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f, vs));
    return_elems_or_empty(l as *T, l.len());
}
@*/

// Std specs for `slice::Iter` (`as_slice`, `len`, `advance_by`), modelled by the slice that remains.

unsafe fn skip_two<'a>(xs: &'a [u8]) -> usize
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& 2 <= xs.len();
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == xs.len() - 2;
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    let r = it.advance_by(2);
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    //@ array_split(xs as *u8, 2);
    //@ close std::slice::elems_alive::<u8>(xs as *u8 + 2, xs.len() - 2, std::slice::ReadAccess(f, drop(2, vs)));
    let n = it.len();
    //@ open std::slice::elems_alive::<u8>(xs as *u8 + 2, xs.len() - 2, _);
    //@ array_join(xs as *u8);
    //@ end_ref_readonly(p);
    n
}

// Safe functions that are given the iterator, for u8: its share is a borrow of the memory (elems_frac_borrowed_from_iter_own_u8).
fn remaining<'a>(mut it: std::slice::Iter<'a, u8>) -> usize {
    //@ let i = it;
    //@ assert <std::slice::Iter<'a, u8>>.own(?t, i) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_iter_own_u8::<'a>(i);
    //@ std::slice::lend_iter_elems::<'a, u8>(i);
    //@ close std::slice::elems_alive::<u8>(i.as_slice() as *u8, i.as_slice().len(), std::slice::OwnerAccess('a, t, q));
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    let n = it.len();
    //@ end_ref_readonly(p);
    //@ open std::slice::elems_alive::<u8>(_, _, _);
    //@ std::slice::return_iter_elems::<'a, u8>(i, 0);
    //@ leak <std::slice::Iter<'a, u8>>.own(_, _);
    n
}

fn skip_one<'a>(mut it: std::slice::Iter<'a, u8>) -> std::slice::Iter<'a, u8> {
    //@ let i = it;
    //@ assert <std::slice::Iter<'a, u8>>.own(?t, i) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_iter_own_u8::<'a>(i);
    //@ std::slice::lend_iter_elems::<'a, u8>(i);
    //@ close std::slice::elems_alive::<u8>(i.as_slice() as *u8, i.as_slice().len(), std::slice::OwnerAccess('a, t, q));
    let _r = unsafe { it.advance_by(1) };
    //@ open std::slice::elems_alive::<u8>(_, _, _);
    //@ std::slice::return_iter_elems::<'a, u8>(it, i.as_slice().len() - it.as_slice().len());
    it
}

// For any T, an owned iterator alone does not show that the memory of its elements is there (for a T with an UnsafeCell the
// share is a nonatomic borrow, which unsafe code can open for good and free the memory).
fn remaining_any_t<'a, T>(mut it: std::slice::Iter<'a, T>) -> usize {
    //@ let i = it;
    //@ assert <std::slice::Iter<'a, T>>.own(?t, i) &*& [?q]lifetime_token('a);
    //@ std::slice::lend_iter_elems::<'a, T>(i); //~should_fail
    it.len()
}

// What is lent cannot be given back for more elements than there were.
unsafe fn return_too_much<'a, T>(it: std::slice::Iter<'a, T>, longer: std::slice::Iter<'a, T>)
//@ req <std::slice::Iter<'a, T>>.own(?t, it) &*& [?q]lifetime_token('a) &*& longer.as_slice() as *T == it.as_slice() as *T &*& longer.as_slice().len() == it.as_slice().len() + 1 &*& [_]std::slice::elems_frac_borrowed::<T>('a, it.as_slice() as *T, it.as_slice().len());
//@ ens true;
{
    //@ std::slice::lend_iter_elems::<'a, T>(it);
    //@ std::slice::return_iter_elems::<'a, T>(longer, 0); //~should_fail
}

// Advancing past the end empties the iterator and reports an error.
unsafe fn skip_too_many<'a>(xs: &'a [u8]) -> bool
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& xs.len() == 1;
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == false;
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    let r = it.advance_by(2);
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
    match r {
        Ok(_) => true,
        Err(_) => false,
    }
}

// `unwrap_unchecked` needs the advance to have succeeded.
unsafe fn skip_two_unchecked_short<'a>(xs: &'a [u8])
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& 1 <= xs.len();
//@ ens [f](xs as *u8)[..xs.len()] |-> vs;
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    it.advance_by(2).unwrap_unchecked(); //~should_fail
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
}

unsafe fn length<'a>(mut it:std::slice::Iter<'a, u8>) -> usize
//@ req std::slice::elems_alive::<u8>(it.as_slice() as *u8, it.as_slice().len(), ?a);
//@ ens std::slice::elems_alive::<u8>(it.as_slice() as *u8, it.as_slice().len(), a) &*& result == it.as_slice().len();
{
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    let n = it.len();
    //@ end_ref_readonly(p);
    n
}

unsafe fn length_wrong<'a>(mut it:std::slice::Iter<'a, u8>) -> usize
//@ req std::slice::elems_alive::<u8>(it.as_slice() as *u8, it.as_slice().len(), ?a);
//@ ens std::slice::elems_alive::<u8>(it.as_slice() as *u8, it.as_slice().len(), a) &*& result == it.as_slice().len() - 1; //~should_fail
{
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    let n = it.len();
    //@ end_ref_readonly(p);
    n
}

unsafe fn second<'a>(it: &mut std::slice::Iter<'a, u8>) -> &'a u8
//@ req *it |-> ?i &*& i.as_slice().len() == 2 &*& std::slice::elems_alive::<u8>(i.as_slice() as *u8, 2, ?a);
//@ ens *it |-> i &*& std::slice::elems_alive::<u8>(i.as_slice() as *u8, 2, a) &*& result as *u8 == i.as_slice() as *u8 + 1;
{
    it.__iterator_get_unchecked(1)
}

unsafe fn third_of_two<'a>(it: &mut std::slice::Iter<'a, u8>) -> &'a u8
//@ req *it |-> ?i &*& i.as_slice().len() == 2 &*& std::slice::elems_alive::<u8>(i.as_slice() as *u8, 2, ?a);
//@ ens true;
{
    it.__iterator_get_unchecked(2) //~should_fail
}

// After the memory is freed, none of the methods may be called.

unsafe fn advance_after_free()
//@ req true;
//@ ens true;
{
    let layout = Layout::new::<u8>();
    let p = alloc(layout);
    if p.is_null() {
        handle_alloc_error(layout);
    }
    p.write(7);
    let x = std::ptr::slice_from_raw_parts_mut(p, 1);
    //@ let r = precreate_slice_ref::<u8>(x as *u8, 1);
    //@ open slice_ref_init_perm::<u8>(r, _, 1);
    //@ open slice_ref_init_perm::<u8>(r + 1, _, 0);
    //@ init_ref_readonly::<u8>(r, 1/2);
    //@ close slice_ref_initialized::<u8>(r + 1, 0);
    //@ close slice_ref_initialized::<u8>(r, 1);
    let xs: &[u8] = &*x;
    //@ points_to_limits(r);
    //@ close [1/2]array::<u8>(r + 1, 0, nil);
    //@ close [1/2]array::<u8>(r, 1, _);
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ open array::<u8>(r, 1, _);
    //@ open array::<u8>(r + 1, 0, _);
    //@ open slice_ref_initialized::<u8>(r, 1);
    //@ open slice_ref_initialized::<u8>(r + 1, 0);
    //@ end_ref_readonly::<u8>(r);
    dealloc(p, layout);
    let _r = it.advance_by(1); //~should_fail
}

unsafe fn as_slice_not_alive<'a>(mut it:std::slice::Iter<'a, u8>)
//@ req it.as_slice().len() == 1;
//@ ens true;
{
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    let _s = it.as_slice(); //~should_fail
    //@ end_ref_readonly(p);
}

unsafe fn len_not_alive<'a>(mut it:std::slice::Iter<'a, u8>)
//@ req it.as_slice().len() == 1;
//@ ens true;
{
    //@ let p = precreate_ref(&it);
    //@ init_ref_readonly(p, 1/2);
    let _n = it.len(); //~should_fail
    //@ end_ref_readonly(p);
}

unsafe fn get_unchecked_not_alive<'a>(it: &mut std::slice::Iter<'a, u8>) -> &'a u8
//@ req *it |-> ?i &*& i.as_slice().len() == 1;
//@ ens *it |-> i;
{
    it.__iterator_get_unchecked(0) //~should_fail
}

// That the elements are shared is not enough: T decides what that means, and it can be `true`.
// (At u8, so that SliceShared holds; for a T in general it does not, see share_alone_any_t in slice_iter_own.rs.)
unsafe fn advance_shared<'a>(xs: &'a [u8])
//@ req [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, ?t, xs);
//@ ens [q]lifetime_token('a);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, xs);
    //@ close std::slice::slice_alive::<u8>(xs as *u8, xs.len(), std::slice::SliceShared('a, t, q));
    let mut it = xs.iter();
    //@ open std::slice::slice_alive::<u8>(xs as *u8, xs.len(), _);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::OwnerAccess('a, t, q)); //~should_fail
    let _r = it.advance_by(1);
}

// The owner of an iterator whose lifetime may have ended
unsafe fn len_after_lifetime<'a, T>(it: std::slice::Iter<'a, T>)
//@ req <std::slice::Iter<'a, T>>.own(?t, it);
//@ ens true;
{
    //@ std::slice::lend_iter_elems::<'a, T>(it); //~should_fail
}

// Making an iterator does not give its ownership.
unsafe fn iter_is_not_owned<'a>(xs: &'a [u8])
//@ req [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, ?t, xs);
//@ ens [q]lifetime_token('a);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, xs);
    //@ close std::slice::slice_alive::<u8>(xs as *u8, xs.len(), std::slice::SliceShared('a, t, q));
    let it = xs.iter();
    //@ open std::slice::slice_alive::<u8>(xs as *u8, xs.len(), _);
    //@ std::slice::lend_iter_elems::<'a, u8>(it); //~should_fail
}

// No part of the memory
unsafe fn no_fraction<'a>(xs: &'a [u8])
//@ req (xs as *u8)[..xs.len()] |-> ?vs;
//@ ens (xs as *u8)[..xs.len()] |-> vs;
{
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(0, vs)); //~should_fail
}

fn main() {}
