// share_ref_begin and share_ref_end: a shared reference that was made while a place was lent may still read it after the lending has ended.
// For every T, also with an UnsafeCell inside. The lemmas are TRUSTED.

#![allow(dead_code)]

// The place is lent, and its value is copied through the reference after the lending has ended.
unsafe fn copy_after<T>(x: *mut T, dst: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& *x |-> ?v &*& (<T>.own)(t, v) &*& *dst |-> _;
//@ ens thread_token(t) &*& type_interp::<T>() &*& *x |-> ?w &*& (<T>.own)(t, w) &*& *dst |-> w;
{
    //@ let k = begin_lifetime();
    //@ let p = precreate_ref(x);
    //@ share_ref_begin::<T>(k, t, p);
    //@ let g = open_frac_borrow(k, ref_initialized_(p), 1/2);
    //@ open [g]ref_initialized_::<T>(p)();
    let r: *const T = &*x;
    //@ close [g]ref_initialized_::<T>(p)();
    //@ close_frac_borrow(g, ref_initialized_(p));
    //@ end_lifetime(k);
    //@ share_ref_end::<T>(k, t, p);
    let y = r.read();
    dst.write(y);
    //@ end_ref_readonly::<T>(p);
}

unsafe fn end_while_alive<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = precreate_ref(x);
    //@ share_ref_begin::<T>(k, t, p);
    //@ share_ref_end::<T>(k, t, p); //~should_fail
}

unsafe fn end_twice<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = precreate_ref(x);
    //@ share_ref_begin::<T>(k, t, p);
    //@ end_lifetime(k);
    //@ share_ref_end::<T>(k, t, p);
    //@ share_ref_end::<T>(k, t, p); //~should_fail
}

unsafe fn lend_twice<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = precreate_ref(x);
    //@ share_ref_begin::<T>(k, t, p);
    //@ let p2 = precreate_ref(x);
    //@ share_ref_begin::<T>(k, t, p2); //~should_fail
}

// The place can't be written before the read through p is given up.
unsafe fn write_before_giving_up(x: *mut u8)
//@ req thread_token(?t) &*& type_interp::<u8>() &*& *x |-> ?v &*& (<u8>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = precreate_ref(x);
    //@ share_ref_begin::<u8>(k, t, p);
    //@ end_lifetime(k);
    //@ share_ref_end::<u8>(k, t, p);
    *x = 1; //~should_fail
}

// Afterwards it can, but p can't be read any more.
unsafe fn read_after_giving_up<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = precreate_ref(x);
    //@ share_ref_begin::<T>(k, t, p);
    //@ end_lifetime(k);
    //@ share_ref_end::<T>(k, t, p);
    //@ end_ref_readonly::<T>(p);
    //@ assert *x |-> _;
    //@ assert [_](*p |-> _); //~should_fail
}

// The value can have changed: there can be a cell in it.
unsafe fn same_value<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = precreate_ref(x);
    //@ share_ref_begin::<T>(k, t, p);
    //@ end_lifetime(k);
    //@ share_ref_end::<T>(k, t, p);
    //@ end_ref_readonly::<T>(p);
    //@ assert *x |-> ?w;
    //@ assert w == v; //~should_fail
}

fn main() {}
