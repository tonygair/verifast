// init_ref_frozen for the elements of a new shared slice (precreate_slice_ref), with loans that are joined by frac_borrow_sep.
// init_ref_frozen is TRUSTED; frac_borrow_sep is trusted and older.

#![allow(dead_code)]

/*@

// Freeze x[..2] for k, set up the new slice p element by element, and join the evidence for p's two elements into one loan.
lem lend_two<T>(k: lifetime_t, t: thread_id_t, x: *T, v0: T, v1: T) -> *T
    nonghost_callers_only
    req type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& [?q]lifetime_token(k) &*&
        *x |-> v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> v1 &*& (<T>.own)(t, v1);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*&
        share_Freeze_end_token::<T>(k, t, x, v0) &*& share_Freeze_end_token::<T>(k, t, x + 1, v1) &*&
        [_]frac_borrow(k, mk_points_to(x, v0)) &*& [_]frac_borrow(k, mk_points_to(x + 1, v1)) &*&
        slice_ref_precreated_token::<T>(x, 2, result) &*&
        [_]frac_borrow(k, mk_points_to(result, v0)) &*& [_]frac_borrow(k, mk_points_to(result + 1, v1)) &*&
        [_]frac_borrow(k, sep_(ref_initialized_(result), ref_initialized_(result + 1)));
{
    share_Freeze_begin(k, t, x);
    share_Freeze_begin(k, t, x + 1);
    let p = precreate_slice_ref::<T>(x, 2);
    open slice_ref_init_perm::<T>(p, x, 2);
    open slice_ref_init_perm::<T>(p + 1, x + 1, 1);
    open slice_ref_init_perm::<T>(p + 2, x + 2, 0);
    init_ref_frozen(k, t, p, v0);
    init_ref_frozen(k, t, p + 1, v1);
    frac_borrow_sep(k, ref_initialized_(p), ref_initialized_(p + 1));
    return p;
}

@*/

// Take the evidence for the whole slice out of the joined loan, put it back, and get the elements back.
unsafe fn control<T>(x: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens thread_token(t) &*& type_interp::<T>() &*& *x |-> v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> v1 &*& (<T>.own)(t, v1);
{
    //@ let k = begin_lifetime();
    //@ let p = lend_two(k, t, x, v0, v1);
    //@ let g = open_frac_borrow(k, sep_(ref_initialized_(p), ref_initialized_(p + 1)), 1/2);
    //@ open [g]sep_(ref_initialized_::<T>(p), ref_initialized_::<T>(p + 1))();
    //@ open [g]ref_initialized_::<T>(p)();
    //@ open [g]ref_initialized_::<T>(p + 1)();
    //@ close [g]slice_ref_initialized::<T>(p + 2, 0);
    //@ close [g]slice_ref_initialized::<T>(p + 1, 1);
    //@ close [g]slice_ref_initialized::<T>(p, 2);
    //@ open [g]slice_ref_initialized::<T>(p, 2);
    //@ open [g]slice_ref_initialized::<T>(p + 1, 1);
    //@ open [g]slice_ref_initialized::<T>(p + 2, 0);
    //@ close [g]ref_initialized_::<T>(p)();
    //@ close [g]ref_initialized_::<T>(p + 1)();
    //@ close [g]sep_(ref_initialized_::<T>(p), ref_initialized_::<T>(p + 1))();
    //@ close_frac_borrow(g, sep_(ref_initialized_(p), ref_initialized_(p + 1)));
    //@ end_lifetime(k);
    //@ share_Freeze_end(k, t, x);
    //@ share_Freeze_end(k, t, x + 1);
    //@ leak slice_ref_precreated_token(x, 2, p);
}

// The reads of x and p are the same memory. Joined, they still don't allow a write.
unsafe fn write_with_joined_reads<T>(x: *mut T, y: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *y |-> ?w &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = lend_two(k, t, x, v0, v1);
    //@ frac_borrow_sep(k, mk_points_to(x, v0), mk_points_to(p, v0));
    //@ let f = open_frac_borrow(k, sep_(mk_points_to(x, v0), mk_points_to(p, v0)), 1/2);
    //@ open [f]sep_(mk_points_to::<T>(x, v0), mk_points_to::<T>(p, v0))();
    //@ open [f]mk_points_to::<T>(x, v0)();
    //@ open [f]mk_points_to::<T>(p, v0)();
    let z = y.read();
    x.write(z); //~should_fail
}

// The same joined reads don't contradict each other, also if T has size zero.
unsafe fn no_contradiction<T>(x: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = lend_two(k, t, x, v0, v1);
    //@ frac_borrow_sep(k, mk_points_to(p, v0), mk_points_to(p + 1, v1));
    //@ frac_borrow_sep(k, mk_points_to(x, v0), sep_(mk_points_to(p, v0), mk_points_to(p + 1, v1)));
    //@ let f = open_frac_borrow(k, sep_(mk_points_to(x, v0), sep_(mk_points_to(p, v0), mk_points_to(p + 1, v1))), 1/2);
    //@ open [f]sep_(mk_points_to::<T>(x, v0), sep_(mk_points_to::<T>(p, v0), mk_points_to::<T>(p + 1, v1)))();
    //@ open [f]sep_(mk_points_to::<T>(p, v0), mk_points_to::<T>(p + 1, v1))();
    //@ open [f]mk_points_to::<T>(x, v0)();
    //@ open [f]mk_points_to::<T>(p, v0)();
    //@ open [f]mk_points_to::<T>(p + 1, v1)();
    //@ points_to_limits(x);
    //@ points_to_limits(p);
    //@ points_to_limits(p + 1);
    //@ assert false; //~should_fail
}

// The read of p joined with itself: more than one part, but never all of it.
unsafe fn joined_with_itself<T>(x: *mut T, y: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *y |-> ?w &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = lend_two(k, t, x, v0, v1);
    //@ frac_borrow_sep(k, mk_points_to(p, v0), mk_points_to(p, v0));
    //@ let f = open_frac_borrow(k, sep_(mk_points_to(p, v0), mk_points_to(p, v0)), 1/2);
    //@ open [f]sep_(mk_points_to::<T>(p, v0), mk_points_to::<T>(p, v0))();
    //@ open [f]mk_points_to::<T>(p, v0)();
    //@ open [f]mk_points_to::<T>(p, v0)();
    //@ assert [1](*p |-> v0); //~should_fail
}

// Evidence for one element isn't evidence for the whole slice.
unsafe fn one_element_missing<T>(x: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_slice_ref::<T>(x, 2);
    //@ open slice_ref_init_perm::<T>(p, x, 2);
    //@ init_ref_frozen(k, t, p, v0);
    //@ frac_borrow_sep(k, ref_initialized_(p), ref_initialized_(p + 1)); //~should_fail
}

// Only x is frozen: that doesn't set up the second element of the slice.
unsafe fn neighbour_not_frozen<T>(x: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_slice_ref::<T>(x, 2);
    //@ open slice_ref_init_perm::<T>(p, x, 2);
    //@ open slice_ref_init_perm::<T>(p + 1, x + 1, 1);
    //@ init_ref_frozen(k, t, p + 1, v0); //~should_fail
}

// Loans for different lifetimes can't be joined.
unsafe fn two_lifetimes<T>(x: *mut T, y: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1) &*& *y |-> ?w &*& (<T>.own)(t, w);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let k1 = begin_lifetime();
    //@ let p = lend_two(k, t, x, v0, v1);
    //@ share_Freeze_begin(k1, t, y);
    //@ let p1 = precreate_ref(y);
    //@ init_ref_frozen(k1, t, p1, w);
    //@ frac_borrow_sep(k, mk_points_to(p, v0), mk_points_to(p1, w)); //~should_fail
}

// k can't end while a part of the joined loan is taken out.
unsafe fn end_while_open<T>(x: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = lend_two(k, t, x, v0, v1);
    //@ let g = open_frac_borrow(k, sep_(ref_initialized_(p), ref_initialized_(p + 1)), 1/2);
    //@ end_lifetime(k); //~should_fail
}

// The joined loan can't be opened after the end of k.
unsafe fn open_after_end<T>(x: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    *x |-> ?v0 &*& (<T>.own)(t, v0) &*& *(x + 1) |-> ?v1 &*& (<T>.own)(t, v1);
@*/
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ let p = lend_two(k, t, x, v0, v1);
    //@ end_lifetime(k);
    //@ let g = open_frac_borrow(k, sep_(ref_initialized_(p), ref_initialized_(p + 1)), 1/2); //~should_fail
}

fn main() {}
