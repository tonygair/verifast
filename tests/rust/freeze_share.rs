// Freeze sharing (share_Freeze_begin / share_Freeze_end): for a T with is_Freeze(typeid(T)), owning `*l` can be
// split for a lifetime into a share of l plus a fractional borrow of the bytes, and the same value comes back.
// No concrete type has an is_Freeze fact (VeriFast erases UnsafeCell<U> to U, and a crate may define a share that
// writes), so the fact can only come from a precondition.

#![allow(dead_code)]

use std::cell::UnsafeCell;

// Read `*l` while it is shared, then give the same value back.
unsafe fn read_while_shared<T>(l: *mut T, dst: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *l |-> ?v &*& (<T>.own)(t, v) &*& *dst |-> _;
//@ ens thread_token(t) &*& type_interp::<T>() &*& *l |-> v &*& (<T>.own)(t, v) &*& *dst |-> v;
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, l);
    //@ assert [_](<T>.share)(k, t, l);
    //@ let f = open_frac_borrow(k, mk_points_to(l, v), 1);
    //@ open [f]mk_points_to::<T>(l, v)();
    let x = l.read();
    dst.write(x);
    //@ close [f]mk_points_to::<T>(l, v)();
    //@ close_frac_borrow(f, mk_points_to(l, v));
    //@ end_lifetime(k);
    //@ share_Freeze_end(k, t, l);
}

// The fact passes from a caller's precondition.
unsafe fn caller_with_freeze<T>(l: *mut T, dst: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& *l |-> ?v &*& (<T>.own)(t, v) &*& *dst |-> _;
//@ ens thread_token(t) &*& type_interp::<T>() &*& *l |-> v &*& (<T>.own)(t, v) &*& *dst |-> v;
{
    read_while_shared(l, dst);
}

// A generic T without the fact is refused.
unsafe fn generic_without_freeze<T>(l: *mut T)
//@ req thread_token(?t) &*& type_interp::<T>() &*& *l |-> ?v &*& (<T>.own)(t, v);
//@ ens thread_token(t) &*& type_interp::<T>() &*& *l |-> v &*& (<T>.own)(t, v);
{
    //@ let k = begin_lifetime();
    //@ share_Freeze_begin(k, t, l); //~should_fail
    //@ end_lifetime(k);
    //@ share_Freeze_end(k, t, l);
}

// UnsafeCell<u8> (not Freeze; VeriFast erases it to u8) is refused: there is no fact for u8 either.
unsafe fn unsafe_cell_refused(l: *mut UnsafeCell<u8>, dst: *mut UnsafeCell<u8>)
//@ req thread_token(?t) &*& *l |-> ?v &*& *dst |-> _;
//@ ens thread_token(t) &*& *l |-> v &*& *dst |-> v;
{
    //@ produce_type_interp::<u8>();
    read_while_shared(l, dst); //~should_fail
    //@ leak type_interp::<u8>();
}

// A user-defined type is refused even when rustc says it is Freeze: its crate controls its share predicate (it
// could define a Cell-like one that writes the bytes), so no is_Freeze fact exists for it.
pub struct S {
    v: u8,
}

unsafe fn user_type_refused(l: *mut S, dst: *mut S)
//@ req thread_token(?t) &*& *l |-> ?v &*& (<S>.own)(t, v) &*& *dst |-> _;
//@ ens thread_token(t) &*& *l |-> v &*& (<S>.own)(t, v) &*& *dst |-> v;
{
    //@ produce_type_interp::<S>();
    read_while_shared(l, dst); //~should_fail
    //@ leak type_interp::<S>();
}

fn main() {}
