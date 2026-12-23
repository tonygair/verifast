// Must-fail cases for the generated S_subtype and for std::alloc::Allocator_share_upcast: S_subtype never relates an
// invariant parameter, never reverses a covariant or contravariant one, and Allocator_share_upcast has no way back, keeps
// the place and the alloc_id, and needs is_subtype_of of the allocator types (none for an invariant `*mut A`).
// A failed precondition of a lemma outside the function is reported at that lemma, so preconditions are asserted here.

// Covariant in T, invariant in U.
pub struct Mixed<T, U> {
    x: T,
    c: *mut U,
}

// Contravariant in 'a.
pub struct Contra<'a> {
    f: fn(&'a u8),
}

/*@

pred<T, U> <Mixed<T, U>>.own(t, v) = <T>.own(t, v.x);

lem Mixed_own_mono<T0, T1, U>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<U>() &*& Mixed_own::<T0, U>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<U>() &*& Mixed_own::<T1, U>(t, Mixed::<T1, U> { x: upcast(v.x), c: v.c });
{
    open Mixed_own::<T0, U>(t, v);
    own_mono::<T0, T1>(t, v.x);
    close Mixed_own::<T1, U>(t, Mixed::<T1, U> { x: upcast(v.x), c: v.c });
}

lem Mixed_drop<T, U>()
    req Mixed_own::<T, U>(?t, ?v);
    ens <T>.own(t, v.x);
{
    open Mixed_own::<T, U>(t, v);
}

lem Mixed_send<T, U>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<U>() &*& is_Send(typeid(Mixed<T, U>)) == true &*& Mixed_own::<T, U>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<U>() &*& Mixed_own::<T, U>(t1, v);
{
    open Mixed_own::<T, U>(t0, v);
    Send::send::<T>(t0, t1, v.x);
    close Mixed_own::<T, U>(t1, v);
}

pred<'a> <Contra<'a>>.own(t, v) = true;

lem Contra_own_mono<'a0, 'a1>()
    req Contra_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a0, 'a1) == true;
    ens Contra_own::<'a1>(t, Contra::<'a1> { f: upcast(v.f) });
{
    open Contra_own::<'a0>(t, v);
    close Contra_own::<'a1>(t, Contra::<'a1> { f: upcast(v.f) });
}

lem Contra_send<'a>(t1: thread_id_t)
    req Contra_own::<'a>(?t0, ?v);
    ens Contra_own::<'a>(t1, v);
{
    open Contra_own::<'a>(t0, v);
    close Contra_own::<'a>(t1, v);
}

// The invariant parameter is not split: U0 <: U1 does not reach Mixed.
lem mixed_invariant_not_split<T0, T1, U0, U1>()
    req is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<U0, U1>() == true;
    ens is_subtype_of::<Mixed<T0, U0>, Mixed<T1, U1>>() == true; //~should_fail
{
    Mixed_subtype::<T0, T1, U0>();
}

// Mixed_subtype asks for T0 <: T1, not T1 <: T0.
lem mixed_covariant_not_reversed<T0, T1, U>()
    req is_subtype_of::<T1, T0>() == true;
    ens is_subtype_of::<Mixed<T0, U>, Mixed<T1, U>>() == true;
{
    assert is_subtype_of::<T0, T1>() == true; //~should_fail
    Mixed_subtype::<T0, T1, U>();
}

// Contra_subtype asks for 'a1 to outlive 'a0 (contravariant), not 'a0 to outlive 'a1.
lem contra_not_covariant<'a0, 'a1>()
    req lifetime_inclusion('a1, 'a0) == true;
    ens is_subtype_of::<Contra<'a0>, Contra<'a1>>() == true;
{
    assert lifetime_inclusion('a0, 'a1) == true; //~should_fail
    Contra_subtype::<'a0, 'a1>();
}

// Nothing else gives the contravariant fact the covariant way.
lem contra_no_covariant_fact<'a0, 'a1>()
    req lifetime_inclusion('a1, 'a0) == true;
    ens is_subtype_of::<Contra<'a0>, Contra<'a1>>() == true; //~should_fail
{
}

// No downcast of a shared allocator.
lem allocator_share_no_downcast<A0, A1>(l: *A0)
    req type_interp::<A0>() &*& type_interp::<A1>() &*& is_subtype_of::<A0, A1>() == true &*& [_]std::alloc::Allocator_share::<A1>(?k, ?t, l as *A1, ?alloc_id);
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& [_]std::alloc::Allocator_share::<A0>(k, t, l, alloc_id); //~should_fail
{
}

// The upcast needs A0 <: A1.
lem allocator_share_needs_subtype<A0, A1>(l: *A0)
    req type_interp::<A0>() &*& type_interp::<A1>() &*& [_]std::alloc::Allocator_share::<A0>(?k, ?t, l, ?alloc_id);
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& [_]std::alloc::Allocator_share::<A1>(k, t, l as *A1, alloc_id);
{
    assert is_subtype_of::<A0, A1>() == true; //~should_fail
    std::alloc::Allocator_share_upcast::<A0, A1>(l);
}

// It keeps the alloc_id.
lem allocator_share_keeps_id<A0, A1>(l: *A0)
    req type_interp::<A0>() &*& type_interp::<A1>() &*& is_subtype_of::<A0, A1>() == true &*& [_]std::alloc::Allocator_share::<A0>(?k, ?t, l, ?alloc_id);
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& [_]std::alloc::Allocator_share::<A1>(k, t, l as *A1, ?alloc_id1) &*& alloc_id1 != alloc_id; //~should_fail
{
    std::alloc::Allocator_share_upcast::<A0, A1>(l);
}

// It keeps the place.
lem allocator_share_keeps_place<A0, A1>(l: *A0, l2: *A0)
    req type_interp::<A0>() &*& type_interp::<A1>() &*& is_subtype_of::<A0, A1>() == true &*& [_]std::alloc::Allocator_share::<A0>(?k, ?t, l, ?alloc_id) &*& l2 != l;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& [_]std::alloc::Allocator_share::<A1>(k, t, l2 as *A1, alloc_id); //~should_fail
{
    std::alloc::Allocator_share_upcast::<A0, A1>(l);
}

// An invariant allocator type (*mut A) gets no subtype fact from A0 <: A1.
lem allocator_share_invariant<A0, A1>(l: **mut A0)
    req type_interp::<*mut A0>() &*& type_interp::<*mut A1>() &*& is_subtype_of::<A0, A1>() == true &*& [_]std::alloc::Allocator_share::<*mut A0>(?k, ?t, l, ?alloc_id);
    ens type_interp::<*mut A0>() &*& type_interp::<*mut A1>() &*& [_]std::alloc::Allocator_share::<*mut A1>(k, t, l as **mut A1, alloc_id);
{
    assert is_subtype_of::<*mut A0, *mut A1>() == true; //~should_fail
    std::alloc::Allocator_share_upcast::<*mut A0, *mut A1>(l);
}

@*/

fn main() {}
