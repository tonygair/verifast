// S_subtype (generated, trusted, for a struct with a user-written `.own` or `.share` and a parameter that is not
// invariant): from the parameters' subtyping facts, as their variances say, S<..0> is a subtype of S<..1>. An enclosing
// struct's S_share_upcast needs it to call the field type's S_share_upcast: safe_abstraction/raw_vec proves
// RawVec_share_upcast with RawVecInner_subtype (field `inner: RawVecInner<A>`). Must-fail cases: struct_subtype_fail.rs.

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

// Mixed_subtype splits only the covariant parameter; U is the same on both sides.
lem mixed_subtype<T0, T1, U>()
    req is_subtype_of::<T0, T1>() == true;
    ens is_subtype_of::<Mixed<T0, U>, Mixed<T1, U>>() == true;
{
    Mixed_subtype::<T0, T1, U>();
}

// With it, the trusted own_mono applies to the struct type itself.
lem mixed_own_mono_whole<T0, T1, U>(t: thread_id_t, v: Mixed<T0, U>)
    req type_interp::<Mixed<T0, U>>() &*& type_interp::<Mixed<T1, U>>() &*& <Mixed<T0, U>>.own(t, v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<Mixed<T0, U>>() &*& type_interp::<Mixed<T1, U>>() &*& <Mixed<T1, U>>.own(t, upcast(v));
{
    Mixed_subtype::<T0, T1, U>();
    own_mono::<Mixed<T0, U>, Mixed<T1, U>>(t, v);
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

// Contravariant: Contra<'a0> <: Contra<'a1> when 'a1 outlives 'a0.
lem contra_subtype<'a0, 'a1>()
    req lifetime_inclusion('a0, 'a1) == true;
    ens is_subtype_of::<Contra<'a0>, Contra<'a1>>() == true;
{
    Contra_subtype::<'a0, 'a1>();
}

@*/

fn main() {}
