// Issue 610, must-fail cases for `upcast_refl` and `points_to_at_lft_upcast`: they never upcast through an invariant
// parameter (`*mut T`, `Cell<T>`, `UnsafeCell<T>`), never identify two different types, have no way back, and do not
// make a predicate that is not covariant, or a contravariant parameter, pass `S_own_mono`.

use std::cell::{Cell, UnsafeCell};

pub struct S<'a> { s: &'a u8, i: usize }

// Invariant in T three times over, so VeriFast generates no `H_own_mono` (and gives no subtyping fact for T).
pub struct H<T> { c: Cell<T>, u: UnsafeCell<T>, m: *mut T }

/*@

// upcast_refl applies only when the two types are the same.
lem refl_not_across_lifetimes<'a0, 'a1>(v: S<'a0>)
    req true;
    ens upcast::<S<'a0>, S<'a1>>(v) == v; //~should_fail
{
    upcast_refl(v);
}

// Invariant parameters: T0 <: T1 says nothing about *mut T0, Cell<T0> or UnsafeCell<T0>.
lem mut_ptr_invariant<T0, T1>()
    req is_subtype_of::<T0, T1>() == true;
    ens is_subtype_of::<*mut T0, *mut T1>() == true; //~should_fail
{
}

lem cell_invariant<T0, T1>()
    req is_subtype_of::<T0, T1>() == true;
    ens is_subtype_of::<std::cell::Cell<T0>, std::cell::Cell<T1>>() == true; //~should_fail
{
}

lem unsafe_cell_invariant<T0, T1>()
    req is_subtype_of::<T0, T1>() == true;
    ens is_subtype_of::<UnsafeCell<T0>, UnsafeCell<T1>>() == true; //~should_fail
{
}

lem cell_own_not_upcast<T0, T1>(t: thread_id_t, c: std::cell::Cell<T0>)
    req type_interp::<std::cell::Cell<T0>>() &*& type_interp::<std::cell::Cell<T1>>() &*& <std::cell::Cell<T0>>.own(t, c) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<std::cell::Cell<T0>>() &*& type_interp::<std::cell::Cell<T1>>() &*& <std::cell::Cell<T1>>.own(t, upcast(c));
{
    // own_mono's precondition. (A failed precondition of a prelude lemma is reported in the prelude, so it is asserted here.)
    assert is_subtype_of::<std::cell::Cell<T0>, std::cell::Cell<T1>>() == true; //~should_fail
    own_mono::<std::cell::Cell<T0>, std::cell::Cell<T1>>(t, c);
}

lem unsafe_cell_own_not_upcast<T0, T1>(t: thread_id_t, c: UnsafeCell<T0>)
    req type_interp::<UnsafeCell<T0>>() &*& type_interp::<UnsafeCell<T1>>() &*& <UnsafeCell<T0>>.own(t, c) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<UnsafeCell<T0>>() &*& type_interp::<UnsafeCell<T1>>() &*& <UnsafeCell<T1>>.own(t, upcast(c));
{
    assert is_subtype_of::<UnsafeCell<T0>, UnsafeCell<T1>>() == true; //~should_fail
    own_mono::<UnsafeCell<T0>, UnsafeCell<T1>>(t, c);
}

// The memory under a *mut T0 (invariant) cannot be seen at *mut T1 from T0 <: T1.
lem mut_ptr_place_not_upcast<T0, T1>(p: **mut T0)
    req is_subtype_of::<T0, T1>() == true &*& points_to_at_lft::<*mut T0>(?k, p, ?v);
    ens points_to_at_lft::<*mut T1>(k, p as **mut T1, upcast(v));
{
    assert is_subtype_of::<*mut T0, *mut T1>() == true; //~should_fail
    points_to_at_lft_upcast::<*mut T0, *mut T1>(p);
}

// No way back: a place upcast to T1 does not give the T0 value again.
lem place_no_downcast<T0, T1>(p: *T0, v: T0)
    req is_subtype_of::<T0, T1>() == true &*& points_to_at_lft::<T1>(?k, p as *T1, upcast::<T0, T1>(v));
    ens points_to_at_lft::<T0>(k, p, v); //~should_fail
{
}

// The lemma needs T0 <: T1.
lem place_needs_subtype<T0, T1>(p: *T0)
    req points_to_at_lft::<T0>(?k, p, ?v);
    ens points_to_at_lft::<T1>(k, p as *T1, upcast::<T0, T1>(v));
{
    assert is_subtype_of::<T0, T1>() == true; //~should_fail
    points_to_at_lft_upcast::<T0, T1>(p);
}

@*/

// A predicate that lies about T: it says T is no more than `&'static u8`. Covariance would make T1 = &'a u8 pass, which
// is not `&'static u8`, so `W_own_mono` must not be provable.
pub struct W<T> { x: T }

/*@

pred<T> <W<T>>.own(t, v) = <T>.own(t, v.x) &*& is_subtype_of::<T, &'static u8>() == true;

lem W_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& W_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& W_own::<T1>(t, W::<T1> { x: upcast(v.x) });
{
    open W_own::<T0>(t, v);
    own_mono::<T0, T1>(t, v.x);
    upcast_refl(v.x);
    close W_own::<T1>(t, W::<T1> { x: upcast(v.x) }); //~should_fail
}

lem W_drop<T>()
    req W_own::<T>(?t, ?v);
    ens <T>.own(t, v.x);
{
    open W_own::<T>(t, v);
}

lem W_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& W_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& W_own::<T>(t1, v);
{
    open W_own::<T>(t0, v);
    Send::send::<T>(t0, t1, v.x);
    close W_own::<T>(t1, v);
}

@*/

// A contravariant parameter: the obligation gives T1 <: T0, which own_mono (T0 <: T1) cannot use.
pub struct F<T> { f: fn(T), }

/*@

// Holds a T (owned by some thread t0), as if covariant. It does not depend on `t`, so no `F_send` is asked for.
pred<T> <F<T>>.own(t, v) = exists::<pair<thread_id_t, T>>(pair(?t0, ?x)) &*& <T>.own(t0, x);

lem F_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& F_own::<T0>(?t, ?v) &*& is_subtype_of::<T1, T0>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& F_own::<T1>(t, F::<T1> { f: upcast(v.f) });
{
    open F_own::<T0>(t, v);
    open exists::<pair<thread_id_t, T0>>(pair(?t0, ?x));
    assert is_subtype_of::<T0, T1>() == true; //~should_fail
    own_mono::<T0, T1>(t0, x);
}

@*/

fn main() {}
