// init_ref_frozen: a new shared reference to a place that is frozen for a lifetime (share_Freeze_begin) gets both the share and the read.
// The lemma is TRUSTED.

#![allow(dead_code)]

// Make a reference to a frozen place, copy the value through it, and give everything back.
unsafe fn copy_through_ref<T>(x: *mut T, dst: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v) &*& *dst |-> _;
//@ ens thread_token(t) &*& type_interp::<T>() &*& *x |-> v &*& (<T>.own)(t, v) &*& *dst |-> v;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ init_ref_frozen(k, t, p, v);
    //@ let g = open_frac_borrow(k, ref_initialized_(p), 1/2);
    //@ open [g]ref_initialized_::<T>(p)();
    let r: *const T = &*x;
    //@ close [g]ref_initialized_::<T>(p)();
    //@ close_frac_borrow(g, ref_initialized_(p));
    //@ assert [_](<T>.share)(k, t, p);
    //@ let f = open_frac_borrow(k, mk_points_to(p, v), 1/2);
    //@ open [f]mk_points_to::<T>(p, v)();
    let y = r.read();
    dst.write(y);
    //@ close [f]mk_points_to::<T>(p, v)();
    //@ close_frac_borrow(f, mk_points_to(p, v));
    //@ end_lifetime(k);
    //@ share_Freeze_end(k, t, x);
}

// A reference to a frozen reference: p is frozen too.
unsafe fn twice<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens thread_token(t) &*& type_interp::<T>() &*& *x |-> v &*& (<T>.own)(t, v);
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ init_ref_frozen(k, t, p, v);
    //@ let p2 = precreate_ref(p);
    //@ init_ref_frozen(k, t, p2, v);
    //@ assert [_]frac_borrow(k, mk_points_to(p2, v));
    //@ end_lifetime(k);
    //@ share_Freeze_end(k, t, x);
    //@ leak ref_precreated_token(x, p) &*& ref_precreated_token(p, p2);
}

unsafe fn no_freeze<T>(x: *mut T, p: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& ref_init_perm(p, x) &*& exists::<T>(?v) &*& [_]exists::<lifetime_t>(?k) &*& lifetime_token(k) &*&
    [_](<T>.share)(k, t, x) &*& [_]frac_borrow(k, mk_points_to(x, v));
@*/
//@ ens true;
{
    //@ init_ref_frozen(k, t, p, v); //~should_fail
}

unsafe fn no_read<T>(x: *mut T, p: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& ref_init_perm(p, x) &*& exists::<T>(?v) &*& [_]exists::<lifetime_t>(?k) &*& lifetime_token(k) &*&
    [_](<T>.share)(k, t, x);
@*/
//@ ens true;
{
    //@ init_ref_frozen(k, t, p, v); //~should_fail
}

unsafe fn no_share<T>(x: *mut T, p: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& ref_init_perm(p, x) &*& exists::<T>(?v) &*& [_]exists::<lifetime_t>(?k) &*& lifetime_token(k) &*&
    [_]frac_borrow(k, mk_points_to(x, v));
@*/
//@ ens true;
{
    //@ init_ref_frozen(k, t, p, v); //~should_fail
}

// The read of x is lent for another lifetime than the share.
unsafe fn other_lifetime<T>(x: *mut T, p: *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& ref_init_perm(p, x) &*&
    exists::<T>(?v) &*& [_]exists::<pair<lifetime_t, lifetime_t>>(pair(?k, ?k1)) &*& lifetime_token(k) &*& lifetime_token(k1) &*&
    [_](<T>.share)(k, t, x) &*& [_]frac_borrow(k1, mk_points_to(x, v));
@*/
//@ ens true;
{
    //@ init_ref_frozen(k, t, p, v); //~should_fail
}

// The lifetime has ended already.
unsafe fn too_late<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ end_lifetime(k);
    //@ init_ref_frozen(k, t, p, v); //~should_fail
}

// One permission, one setup.
unsafe fn set_up_twice<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ init_ref_frozen(k, t, p, v);
    //@ init_ref_frozen(k, t, p, v); //~should_fail
}

// p can't be read after the end of k.
unsafe fn read_after_end<T>(x: *mut T, dst: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v) &*& *dst |-> _;
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ init_ref_frozen(k, t, p, v);
    //@ end_lifetime(k);
    //@ share_Freeze_end(k, t, x);
    //@ let f = open_frac_borrow(k, mk_points_to(p, v), 1/2); //~should_fail
}

// Ending k gives the place back at x, not at p.
unsafe fn end_at_p<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ init_ref_frozen(k, t, p, v);
    //@ end_lifetime(k);
    //@ share_Freeze_end(k, t, p); //~should_fail
}

// No write through p, also with the read of p and the read of x open together.
unsafe fn write_through_p<T>(x: *mut T, y: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v) &*& *y |-> ?w;
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ init_ref_frozen(k, t, p, v);
    //@ let g = open_frac_borrow(k, ref_initialized_(p), 1/4);
    //@ open [g]ref_initialized_::<T>(p)();
    let r: *const T = &*x;
    //@ let f = open_frac_borrow(k, mk_points_to(p, v), 1/4);
    //@ open [f]mk_points_to::<T>(p, v)();
    //@ let f1 = open_frac_borrow(k, mk_points_to(x, v), 1/4);
    //@ open [f1]mk_points_to::<T>(x, v)();
    let z = y.read();
    (r as *mut T).write(z); //~should_fail
}

// No contradiction from the reads of x and p together, for a T that may have size zero.
unsafe fn both_open<T>(x: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *x |-> ?v &*& (<T>.own)(t, v);
//@ ens true;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, x);
    //@ let p = precreate_ref(x);
    //@ init_ref_frozen(k, t, p, v);
    //@ let f = open_frac_borrow(k, mk_points_to(p, v), 1/4);
    //@ open [f]mk_points_to::<T>(p, v)();
    //@ let f1 = open_frac_borrow(k, mk_points_to(x, v), 1/4);
    //@ open [f1]mk_points_to::<T>(x, v)();
    //@ points_to_limits(x);
    //@ points_to_limits(p);
    //@ assert x as usize != p as usize; //~should_fail
}

fn main() {}
