// Ch16 (Copied's `*r` for `r: &'a T`, `T: Copy`): share_Copy (rust_belt/general.rsspec). For a T with is_Copy(typeid(T)), a
// share for a living k gives a read of the value at l, and an own for it, every time. No concrete type has an is_Copy fact
// (VeriFast erases UnsafeCell<U> to U), so the fact can only come from a precondition.

#![allow(dead_code)]
#![allow(invalid_reference_casting)]

use std::cell::UnsafeCell;

// Copied's shape: copy the value out of a shared reference.
unsafe fn read_copy<'a, T: Copy>(r: &'a T) -> T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& is_Copy(typeid(T)) == true &*& [_](<T>.share('a, t, r));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result);
{
    //@ share_Copy('a, t, r);
    //@ open exists::<T>(?v);
    //@ let f = open_frac_borrow('a, mk_points_to::<T>(r, v), q);
    //@ open [f]mk_points_to::<T>(r, v)();
    let x = *r;
    //@ close [f]mk_points_to::<T>(r, v)();
    //@ close_frac_borrow(f, mk_points_to::<T>(r, v));
    x
}

// Twice: both copies are owned, and they are the same value.
unsafe fn read_twice<'a, T: Copy>(r: &'a T) -> (T, T)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& is_Copy(typeid(T)) == true &*& [_](<T>.share('a, t, r));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result.0) &*& <T>.own(t, result.1) &*& result.0 == result.1;
{
    //@ share_Copy('a, t, r);
    //@ open exists::<T>(?v);
    //@ share_Copy('a, t, r);
    //@ open exists::<T>(?w);
    //@ let f = open_frac_borrow('a, mk_points_to::<T>(r, v), q/2);
    //@ open [f]mk_points_to::<T>(r, v)();
    //@ let g = open_frac_borrow('a, mk_points_to::<T>(r, w), q/2);
    //@ open [g]mk_points_to::<T>(r, w)();
    let x = *r;
    let y = *r;
    //@ close [g]mk_points_to::<T>(r, w)();
    //@ close_frac_borrow(g, mk_points_to::<T>(r, w));
    //@ close [f]mk_points_to::<T>(r, v)();
    //@ close_frac_borrow(f, mk_points_to::<T>(r, v));
    (x, y)
}

// Refused: a generic T without the fact.
unsafe fn without_fact<'a, T: Copy>(r: &'a T)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& [_](<T>.share('a, t, r));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>();
{
    //@ share_Copy('a, t, r); //~should_fail
}

// Refused: there is no fact for a concrete type, so none for UnsafeCell<u8>, which VeriFast erases to u8.
unsafe fn unsafe_cell<'a>(r: &'a UnsafeCell<u8>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<UnsafeCell<u8>>.share('a, t, r));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ produce_type_interp::<UnsafeCell<u8>>();
    //@ share_Copy('a, t, r); //~should_fail
    //@ leak type_interp::<UnsafeCell<u8>>();
}

// Refused: a share is needed.
unsafe fn without_share<'a, T: Copy>(r: &'a T)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& is_Copy(typeid(T)) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>();
{
    //@ share_Copy('a, t, r); //~should_fail
}

// Refused: the lifetime must be alive (its token is needed).
unsafe fn without_token<'a, T: Copy>(r: &'a T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Copy(typeid(T)) == true &*& [_](<T>.share('a, t, r));
//@ ens thread_token(t) &*& type_interp::<T>();
{
    //@ share_Copy('a, t, r); //~should_fail
}

// Refused: the read is only for the value that is there.
unsafe fn wrong_value<'a>(r: &'a T0) -> T0
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T0>() &*& is_Copy(typeid(T0)) == true &*& [_](<T0>.share('a, t, r));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T0>() &*& result.v == 0; //~should_fail
{
    //@ share_Copy('a, t, r);
    //@ open exists::<T0>(?v);
    //@ let f = open_frac_borrow('a, mk_points_to::<T0>(r, v), q);
    //@ open [f]mk_points_to::<T0>(r, v)();
    let x = *r;
    //@ close [f]mk_points_to::<T0>(r, v)();
    //@ close_frac_borrow(f, mk_points_to::<T0>(r, v));
    //@ leak <T0>.own(t, v);
    x
}

#[derive(Clone, Copy)]
struct T0 {
    v: u8,
}

// Refused: the read gives no write.
unsafe fn write_through<'a>(r: &'a T0)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T0>() &*& is_Copy(typeid(T0)) == true &*& [_](<T0>.share('a, t, r));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T0>();
{
    //@ share_Copy('a, t, r);
    //@ open exists::<T0>(?v);
    //@ let f = open_frac_borrow('a, mk_points_to::<T0>(r, v), q);
    //@ open [f]mk_points_to::<T0>(r, v)();
    *(r as *const T0 as *mut T0) = T0 { v: 1 }; //~should_fail
    //@ close [f]mk_points_to::<T0>(r, v)();
    //@ close_frac_borrow(f, mk_points_to::<T0>(r, v));
    //@ leak <T0>.own(t, v);
}

// Refused: the lemma is for real code only (a copy is made by real code), not for a lemma.
/*@
lem ghost_copy<'a, T>(t: thread_id_t, r: *T)
    req [?q]lifetime_token('a) &*& type_interp::<T>() &*& is_Copy(typeid(T)) == true &*& [_](<T>.share('a, t, r));
    ens [q]lifetime_token('a) &*& type_interp::<T>();
{
    share_Copy('a, t, r); //~should_fail
    leak exists::<T>(_) &*& [_]frac_borrow(_, _) &*& (<T>.own)(t, _);
}
@*/

fn main() {}
