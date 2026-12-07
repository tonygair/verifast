// verifast_options{ignore_unwind_paths}
// The std spec of `next` of `slice::Iter`. The caller shows that the elements that remain are still there, as for the other methods (slice_iter_specs.rs).
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};

// The caller can read the elements.
unsafe fn second<'a>(xs: &'a [u8]) -> u8
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs &*& 2 <= xs.len();
//@ ens [f](xs as *u8)[..xs.len()] |-> vs &*& result == nth(1, vs);
{
    let mut it = xs.iter();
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
    let mut it = xs.iter();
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
    let mut it = xs.iter();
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
    let mut it = xs.iter();
    //@ close std::slice::elems_alive::<u8>(xs as *u8, xs.len(), std::slice::ReadAccess(f, vs));
    let _r = it.next();
    //@ open std::slice::elems_alive::<u8>(xs as *u8, xs.len(), _);
}

// A safe function that is given the iterator, for any T, also with interior mutability. The reference is as good as the iterator's lifetime.
fn first<'a, T>(mut it: std::slice::Iter<'a, T>) -> Option<&'a T> {
    //@ let i = it;
    //@ assert <std::slice::Iter<'a, T>>.own(?t, i) &*& [?q]lifetime_token('a);
    //@ std::slice::lend_iter_elems::<'a, T>(i);
    //@ close std::slice::elems_alive::<T>(i.as_slice() as *T, i.as_slice().len(), std::slice::OwnerAccess('a, t, q));
    let r = it.next();
    //@ open std::slice::elems_alive::<T>(_, _, _);
    //@ std::slice::return_iter_elems::<'a, T>(it, i.as_slice().len() - it.as_slice().len());
    //@ leak <std::slice::Iter<'a, T>>.own(_, _);
    match r {
        None => {
            //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::None);
            None
        }
        Some(x) => {
            //@ close_ref_own::<'a, T>(x);
            //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::Some(x));
            Some(x)
        }
    }
}

// Nothing is claimed for a longer lifetime.
unsafe fn not_static<'a, T>(mut it: std::slice::Iter<'a, T>)
//@ req <std::slice::Iter<'a, T>>.own(?t, it) &*& [?q]lifetime_token('a) &*& 1 <= it.as_slice().len();
//@ ens [_]frac_borrow('static, ref_initialized_::<T>(it.as_slice() as *T)); //~should_fail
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
    let mut it = xs.iter();
    //@ close std::slice::elems_alive::<T>(xs as *T, xs.len(), std::slice::ReadAccess(f, vs));
    let _r = it.next();
    //@ open std::slice::elems_alive::<T>(xs as *T, xs.len(), _);
}

// Nothing shows that the elements are there.
unsafe fn no_access<'a, T>(xs: &'a [T])
//@ req true;
//@ ens true;
{
    let mut it = xs.iter();
    it.next(); //~should_fail
}

// That they are shared is not enough: T decides what that means.
unsafe fn only_shared<'a, T>(xs: &'a [T])
//@ req [?q]lifetime_token('a) &*& [_](<T>.share)('a, ?t, xs as *T) &*& xs.len() == 1;
//@ ens [q]lifetime_token('a);
{
    let mut it = xs.iter();
    //@ close std::slice::elems_alive::<T>(xs as *T, 1, std::slice::OwnerAccess('a, t, q)); //~should_fail
    it.next();
}

// The access is for other elements than those that remain.
unsafe fn too_few<'a>(xs: &'a [u8])
//@ req [?f](xs as *u8)[..1] |-> ?vs &*& xs.len() == 2;
//@ ens [f](xs as *u8)[..1] |-> vs;
{
    let mut it = xs.iter();
    //@ close std::slice::elems_alive::<u8>(xs as *u8, 1, std::slice::ReadAccess(f, vs));
    it.next(); //~should_fail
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
    let mut it = xs.iter();
    //@ open slice_ref_initialized::<u8>(r, 1);
    //@ open slice_ref_initialized::<u8>(r + 1, 0);
    //@ end_ref_readonly::<u8>(r);
    dealloc(p, layout);
    it.next(); //~should_fail
}

fn main() {}
