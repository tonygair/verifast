// verifast_options{ignore_unwind_paths}
#![feature(iter_advance_by)]
#![feature(trusted_random_access)]

use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

// Std specs for `slice::Iter` (`as_slice`, `len`, `advance_by`), modelled by the slice that remains.

unsafe fn skip_two<'a>(xs: &'a [u8]) -> usize
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& 2 <= xs.len();
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == xs.len() - 2;
{
    let mut it = xs.iter();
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

// The elements are shared: any T, also with interior mutability.
unsafe fn skip_two_shared<'a, T>(xs: &'a [T])
//@ req [?q]lifetime_token('a) &*& [_]array_share::<T>('a, ?t, xs as *T, xs.len()) &*& 2 <= xs.len();
//@ ens [q]lifetime_token('a);
{
    let mut it = xs.iter();
    //@ close std::slice::elems_alive::<T>(xs as *T, xs.len(), std::slice::ShareAccess('a, t, q));
    it.advance_by(2).unwrap_unchecked();
    //@ open std::slice::elems_alive::<T>(xs as *T, xs.len(), _);
}

// Advancing past the end empties the iterator and reports an error.
unsafe fn skip_too_many<'a>(xs: &'a [u8]) -> bool
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& xs.len() == 1;
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == false;
{
    let mut it = xs.iter();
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
    let mut it = xs.iter();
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
    let xs: &[u8] = &*std::ptr::slice_from_raw_parts_mut(p, 1);
    let mut it = xs.iter();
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

// A share for a lifetime that has ended is not enough.
unsafe fn advance_after_lifetime<'a, T>(xs: &'a [T])
//@ req [_]array_share::<T>('a, ?t, xs as *T, xs.len());
//@ ens true;
{
    let mut it = xs.iter();
    //@ close std::slice::elems_alive::<T>(xs as *T, xs.len(), std::slice::ShareAccess('a, t, 1)); //~should_fail
    let _r = it.advance_by(1);
}

// Nor is no part of the memory, or of the lifetime token.
unsafe fn no_fraction<'a>(xs: &'a [u8])
//@ req (xs as *u8)[..xs.len()] |-> ?vs;
//@ ens (xs as *u8)[..xs.len()] |-> vs;
{
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(0, vs)); //~should_fail
}

unsafe fn no_token<'a, T>(xs: &'a [T])
//@ req [?q]lifetime_token('a) &*& [_]array_share::<T>('a, ?t, xs as *T, xs.len());
//@ ens [q]lifetime_token('a);
{
    //@ close std::slice::elems_alive::<T>(xs as *T, xs.len(), std::slice::ShareAccess('a, t, 0)); //~should_fail
}

fn main() {}
