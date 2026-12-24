// verifast_options{ignore_unwind_paths}
// The std spec of `next` of `slice::Iter`. The caller shows that the elements that remain are still there, as for the other methods (slice_iter_specs.rs).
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

// The caller can read the elements.
unsafe fn second<'a>(xs: &'a [u8]) -> u8
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& 2 <= xs.len();
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == nth(1, vs);
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    it.next();
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
    //@ array_split(xs as *u8, 1);
    //@ close std::slice::elems_alive::<u8>(xs as *u8 + 1, xs.len() - 1, std::slice::ReadAccess(f, drop(1, vs)));
    let r = it.next();
    //@ open std::slice::elems_alive::<u8>(xs as *u8 + 1, xs.len() - 1, _);
    match r {
        Some(x) => {
            //@ open array::<u8>(xs as *u8 + 1, xs.len() - 1, _);
            let v = *x;
            //@ close [f]array::<u8>(xs as *u8 + 1, xs.len() - 1, drop(1, vs));
            //@ array_join(xs as *u8);
            //@ drop_n_plus_one(1, vs);
            v
        }
        None => std::process::abort()
    }
}

unsafe fn none_if_empty<'a>(xs: &'a [u8]) -> bool
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& xs.len() == 0;
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == true;
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    let r = it.next();
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
    match r {
        Some(_x) => false,
        None => true
    }
}

unsafe fn maybe_empty<'a>(xs: &'a [u8]) -> bool
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs;
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == true; //~should_fail
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    let r = it.next();
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
    match r {
        Some(_x) => true,
        None => false
    }
}

unsafe fn consistent<'a>(xs: &'a [u8])
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs;
//@ ens false; //~should_fail
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    let _r = it.next();
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
}

// A safe function that is given the iterator, for u8 (its share is a borrow of the memory).
fn skip_first<'a>(mut it: std::slice::Iter<'a, u8>) -> std::slice::Iter<'a, u8> {
    //@ let i = it;
    //@ assert <std::slice::Iter<'a, u8>>.own(?t, i) &*& [?q]lifetime_token('a);
    //@ std::slice::elems_frac_borrowed_from_iter_own_u8::<'a>(i);
    //@ std::slice::lend_iter_elems::<'a, u8>(i);
    //@ close std::slice::elems_alive::<u8>(i.as_slice() as *u8, i.as_slice().len(), std::slice::OwnerAccess('a, t, q));
    let _r = it.next();
    //@ open std::slice::elems_alive::<u8>(_, _, _);
    //@ std::slice::return_iter_elems::<'a, u8>(it, i.as_slice().len() - it.as_slice().len());
    it
}

// For any T, also with interior mutability, when the caller shows that the memory of the elements is borrowed for 'a.
unsafe fn skip_first_any_t<'a, T>(mut it: std::slice::Iter<'a, T>) -> std::slice::Iter<'a, T>
//@ req <std::slice::Iter<'a, T>>.own(?t, it) &*& [?q]lifetime_token('a) &*& [_]std::slice::elems_frac_borrowed::<T>('a, it.as_slice() as *T, it.as_slice().len());
//@ ens <std::slice::Iter<'a, T>>.own(t, result) &*& [q]lifetime_token('a);
{
    //@ let i = it;
    //@ std::slice::lend_iter_elems::<'a, T>(i);
    //@ close std::slice::elems_alive::<T>(i.as_slice() as *T, i.as_slice().len(), std::slice::OwnerAccess('a, t, q));
    let _r = it.next();
    //@ open std::slice::elems_alive::<T>(_, _, _);
    //@ std::slice::return_iter_elems::<'a, T>(it, i.as_slice().len() - it.as_slice().len());
    it
}

// The result gives no new access, also if the caller owns the iterator.
unsafe fn owner_gets_no_ref<'a, T>(mut it: std::slice::Iter<'a, T>)
//@ req <std::slice::Iter<'a, T>>.own(?t, it) &*& [?q]lifetime_token('a) &*& 1 <= it.as_slice().len() &*& [_]std::slice::elems_frac_borrowed::<T>('a, it.as_slice() as *T, it.as_slice().len());
//@ ens [_]frac_borrow('a, ref_initialized_::<T>(it.as_slice() as *T)); //~should_fail
{
    //@ let i = it;
    //@ std::slice::lend_iter_elems::<'a, T>(i);
    //@ close std::slice::elems_alive::<T>(i.as_slice() as *T, i.as_slice().len(), std::slice::OwnerAccess('a, t, q));
    let _r = it.next();
    //@ open std::slice::elems_alive::<T>(_, _, _);
    //@ leak std::slice::iter_elems_lent::<T>(_, _, _, _, _);
}

// Who can only read the elements gets no share of them.
unsafe fn no_share<'a, T>(xs: &'a [T])
//@ req [?f](xs as *T)[..xs.len()] |-> ?vs &*& 1 <= xs.len();
//@ ens [f](xs as *T)[..xs.len()] |-> vs &*& [_](<T>.share)('a, ?t, xs as *T); //~should_fail
{
    //@ lend_slice_alive(xs);
    let mut it = xs.iter();
    //@ return_slice_alive(xs);
    //@ close std::slice::elems_alive::<T>(xs as *T, xs.len(), std::slice::ReadAccess(f, vs));
    let _r = it.next();
    //@ open std::slice::elems_alive::<T>(xs as *T, xs.len(), _);
}

// Nothing shows that the elements are there.
unsafe fn no_access<'a, T>(xs: &'a [T])
//@ req true;
//@ ens true;
{
    let mut it = xs.iter(); //~should_fail
    it.next();
}

// That they are shared is not enough: OwnerAccess is for the elements of an owned iterator. (At u8, so that SliceShared holds.)
unsafe fn only_shared<'a>(xs: &'a [u8])
//@ req [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, ?t, xs) &*& xs.len() == 1;
//@ ens [q]lifetime_token('a);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, xs);
    //@ close std::slice::slice_alive::<u8>(xs as *u8, xs.len(), std::slice::SliceShared('a, t, q));
    let mut it = xs.iter();
    //@ open std::slice::slice_alive::<u8>(xs as *u8, xs.len(), _);
    //@ close std::slice::elems_alive::<u8>(xs as *u8, 1, std::slice::OwnerAccess('a, t, q)); //~should_fail
    it.next();
}

// The access is for other elements than those that remain.
unsafe fn too_few<'a>(xs: &'a [u8])
//@ req [?f](xs as *u8)[..1] |-> ?vs &*& xs.len() == 2;
//@ ens [f](xs as *u8)[..1] |-> vs;
{
    let mut it = xs.iter(); //~should_fail
    //@ close std::slice::elems_alive::<u8>(xs as *u8, 1, std::slice::ReadAccess(f, vs));
    it.next();
    //@ open std::slice::elems_alive::<u8>(xs as *u8, 1, _);
}

unsafe fn after_free()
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
    it.next(); //~should_fail
}

fn main() {}
