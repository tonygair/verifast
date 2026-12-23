// Ch16 (Cloned's `try_get_unchecked(..).clone()`). Two parts:
// - The contract of the safe trait fn Clone::clone (bin/rust/std/lib.rsspec): a share of `*self` for a living k gives an owned Self.
// - A shared reborrow `&*r` of a local shared reference r (here a call's result) can use create_ref_shared (aliasing.rsspec)
//   when the proof has precreated a reference for the place: create_ref plus a share of the place for a living lifetime.

#![allow(dead_code)]

// Stands for a callee that returns a shared reference with its own, as try_get_unchecked does for Cloned (its body is not the point).
unsafe fn get_ref<'a, T: 'a>(p: *const T) -> &'a T
//@ req thread_token(?t) &*& [_](<T>.share('a, t, p));
//@ ens thread_token(t) &*& [_](<T>.share('a, t, result)) &*& result == p;
//@ on_unwind_ens false;
{
    std::process::abort()
}

// Cloned's shape.
unsafe fn clone_through<'a, T: Clone + 'a>(p: *const T) -> T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& [_](<T>.share('a, t, p));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>();
{
    let r = get_ref::<'a, T>(p);
    //@ let c = precreate_ref(r);
    //@ init_ref_share('a, t, c);
    //@ let f = open_frac_borrow('a, ref_initialized_(c), q/2);
    //@ open [f]ref_initialized_::<T>(c)();
    let x = r.clone()/*@ on_unwind { close [f]ref_initialized_::<T>(c)(); close_frac_borrow(f, ref_initialized_(c)); } @*/;
    //@ close [f]ref_initialized_::<T>(c)();
    //@ close_frac_borrow(f, ref_initialized_(c));
    x
}

// Refused: without a precreated reference, the reborrow rule is used, and nothing gives ref_initialized of r.
unsafe fn no_precreate<'a, T: Clone + 'a>(p: *const T) -> T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& [_](<T>.share('a, t, p));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>();
{
    let r = get_ref::<'a, T>(p);
    r.clone() //~should_fail
}

// Refused: a precreated reference that is not initialized.
unsafe fn not_initialized<'a, T: Clone + 'a>(p: *const T) -> T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& [_](<T>.share('a, t, p));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>();
{
    let r = get_ref::<'a, T>(p);
    //@ let c = precreate_ref(r);
    r.clone() //~should_fail
}

unsafe fn give_back<'a, T: 'a>(p: *const T) -> &'a T
//@ req true;
//@ ens result == p;
//@ on_unwind_ens false;
{
    std::process::abort()
}

// Refused: create_ref_shared asks for a share of the place for a living lifetime. Here the reference initialized from
// the memory (init_ref_readonly) is there, but no share: G339's shape for a local, which create_ref alone would accept.
unsafe fn no_share(p: *const u8) -> u8
//@ req [?g](*p |-> ?v);
//@ ens [g](*p |-> v);
{
    let r = give_back::<u8>(p);
    //@ let c = precreate_ref(r);
    //@ init_ref_readonly(c, 1/2);
    let x = *(&*r); //~should_fail
    //@ end_ref_readonly(c);
    x
}

// Refused: the share is there, but the lifetime is not alive (no token is left: all of it is in the open borrow).
unsafe fn no_token<'a, T: Clone + 'a>(p: *const T) -> T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& [_](<T>.share('a, t, p));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>();
{
    let r = get_ref::<'a, T>(p);
    //@ let c = precreate_ref(r);
    //@ init_ref_share('a, t, c);
    //@ let f = open_frac_borrow('a, ref_initialized_(c), q);
    //@ open [f]ref_initialized_::<T>(c)();
    let x = r.clone(); //~should_fail
    //@ close [f]ref_initialized_::<T>(c)();
    //@ close_frac_borrow(f, ref_initialized_(c));
    x
}

// Refused: Clone::clone gives an own, nothing about the value.
unsafe fn clone_equal<'a, T: Clone + 'a>(p: *const T) -> T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& [_](<T>.share('a, t, p)) &*& [_](*p |-> ?v);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result) &*& result == v; //~should_fail
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>();
{
    let r = get_ref::<'a, T>(p);
    //@ let c = precreate_ref(r);
    //@ init_ref_share('a, t, c);
    //@ let f = open_frac_borrow('a, ref_initialized_(c), q/2);
    //@ open [f]ref_initialized_::<T>(c)();
    let x = r.clone()/*@ on_unwind { close [f]ref_initialized_::<T>(c)(); close_frac_borrow(f, ref_initialized_(c)); } @*/;
    //@ close [f]ref_initialized_::<T>(c)();
    //@ close_frac_borrow(f, ref_initialized_(c));
    x
}

// Refused: Clone::clone may panic, so the unwind path must give back what was taken.
unsafe fn no_unwind_cleanup<'a, T: Clone + 'a>(p: *const T) -> T
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& type_interp::<T>() &*& [_](<T>.share('a, t, p));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>() &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& type_interp::<T>(); //~should_fail
{
    let r = get_ref::<'a, T>(p);
    //@ let c = precreate_ref(r);
    //@ init_ref_share('a, t, c);
    //@ let f = open_frac_borrow('a, ref_initialized_(c), q/2);
    //@ open [f]ref_initialized_::<T>(c)();
    let x = r.clone();
    //@ close [f]ref_initialized_::<T>(c)();
    //@ close_frac_borrow(f, ref_initialized_(c));
    x
}

pub struct S { x: u8 }

// Refused: a crate impl of Clone::clone whose contract asks for more than the trait's. Generic code relies on the trait's
// contract; a safe fn's contract is checked against the one VeriFast generates for its signature, which is the trait's.
impl Clone for S {
    fn clone(&self) -> S
    //@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [_](<S>.share(k, t, self)) &*& 1 == 2; //~should_fail
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <S>.own(t, result);
    {
        S { x: 0 }
    }
}

fn main() {}
