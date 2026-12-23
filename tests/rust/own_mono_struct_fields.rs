// verifast_options{ignore_unwind_paths}

// Issue 610: the variance obligation `S_own_mono` proved, without `assume`, for structs shaped like RawVecInner, RawVec
// and Vec: an allocator-like type parameter, a `PhantomData<T>`, fields of a parameter-free struct type (as `Unique<u8>`
// and `Cap` in RawVecInner), uninitialised element memory (RawVec) and initialised elements with their `own` (Vec).
// It uses the prelude lemmas `upcast_refl` (a field whose type has no parameter of the struct) and
// `points_to_at_lft_upcast` (owned, initialised memory at a supertype), and composes: Vec's proof uses RawVec's, whose
// proof uses RawVecInner's.

use std::marker::PhantomData;

pub struct Ptr { p: *mut u8 }

pub struct Cap { c: usize }

pub struct Inner<A> { ptr: Ptr, cap: Cap, alloc: A }

pub struct Buf<T, A> { inner: Inner<A>, _marker: PhantomData<T> }

pub struct V<T, A> { buf: Buf<T, A>, len: usize }

/*@

pred <Ptr>.own(t, v) = true;
pred <Cap>.own(t, v) = true;

// The lifetime of the block at p.
fix buf_lft(p: *u8) -> lifetime_t;

pred Inner_pred<A>(t: thread_id_t, v: Inner<A>, p: *u8, cap: usize) =
    <A>.own(t, v.alloc) &*& p == v.ptr.p &*& cap == v.cap.c &*& cap <= 1000;

pred<A> <Inner<A>>.own(t, v) = Inner_pred(t, v, _, _);

lem Inner_pred_upcast<A0, A1>(v: Inner<A0>)
    req type_interp::<A0>() &*& type_interp::<A1>() &*& Inner_pred::<A0>(?t, v, ?p, ?cap) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& Inner_pred::<A1>(t, upcast(v), p, cap);
{
    open Inner_pred::<A0>(t, v, p, cap);
    Inner_upcast::<A0, A1>(v);
    own_mono::<A0, A1>(t, v.alloc);
    upcast_refl(v.ptr);
    upcast_refl(v.cap);
    close Inner_pred::<A1>(t, upcast(v), p, cap);
}

lem Inner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& Inner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& Inner_own::<A1>(t, Inner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    open Inner_own::<A0>(t, v);
    Inner_pred_upcast::<A0, A1>(v);
    Inner_upcast::<A0, A1>(v);
    close Inner_own::<A1>(t, upcast(v));
}

lem Inner_send<A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(Inner<A>)) == true &*& Inner_own::<A>(?t0, ?v);
    ens type_interp::<A>() &*& Inner_own::<A>(t1, v);
{
    // Inner holds a raw pointer, so it is not Send.
    assert is_Send(typeid(Inner<A>)) == false;
}

lem Inner_drop<A>()
    req Inner_own::<A>(?t, ?v);
    ens Ptr_own(t, v.ptr) &*& Cap_own(t, v.cap) &*& <A>.own(t, v.alloc);
{
    open Inner_own::<A>(t, v);
    open Inner_pred::<A>(t, v, _, _);
    close Ptr_own(t, v.ptr);
    close Cap_own(t, v.cap);
}

pred Buf_pred<T, A>(t: thread_id_t, v: Buf<T, A>, p: *u8, ptr: *T, cap: usize) =
    Inner_pred(t, v.inner, p, cap) &*& ptr == p as *T &*& ptr as usize % std::mem::align_of::<T>() == 0 &*& ptr as usize != 0;

pred<T, A> <Buf<T, A>>.own(t, v) = Buf_pred(t, v, ?p, ?ptr, ?cap) &*& array_at_lft_(buf_lft(p), ptr, cap, _);

lem Buf_pred_upcast<T0, T1, A0, A1>(v: Buf<T0, A0>)
    req type_interp::<A0>() &*& type_interp::<A1>() &*& Buf_pred::<T0, A0>(?t, v, ?p, ?ptr, ?cap) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& Buf_pred::<T1, A1>(t, upcast(v), p, ptr as *T1, cap);
{
    open Buf_pred::<T0, A0>(t, v, p, ptr, cap);
    Buf_upcast::<T0, T1, A0, A1>(v);
    Inner_pred_upcast::<A0, A1>(v.inner);
    subtype_layout::<T0, T1>();
    close Buf_pred::<T1, A1>(t, upcast(v), p, ptr as *T1, cap);
}

// Uninitialised memory at a supertype: through bytes, with the prelude's lemmas. No new fact needed.
lem array_at_lft__upcast<T0, T1>(p: *T0, n: usize)
    req is_subtype_of::<T0, T1>() == true &*& array_at_lft_::<T0>(?k, p, n, _) &*& std::mem::size_of::<T0>() != 0 || p as usize != 0;
    ens array_at_lft_::<T1>(k, p as *T1, n, _);
{
    subtype_layout::<T0, T1>();
    if n == 0 {
        open array_at_lft_::<T0>(k, p, 0, _);
        close array_at_lft_::<T1>(k, p as *T1, 0, nil);
    } else {
        // For n != 0 this gives the alignment of p.
        array_at_lft__to_u8s_at_lft_::<T0>(p, n);
        u8s_at_lft__to_array_at_lft_::<T1>(p as *T1, n);
    }
}

lem Buf_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& Buf_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& Buf_own::<T1, A1>(t, Buf::<T1, A1> { inner: upcast(v.inner) });
{
    open Buf_own::<T0, A0>(t, v);
    assert Buf_pred::<T0, A0>(t, v, ?p, ?ptr, ?cap);
    open Buf_pred::<T0, A0>(t, v, p, ptr, cap);
    close Buf_pred::<T0, A0>(t, v, p, ptr, cap);
    Buf_pred_upcast::<T0, T1, A0, A1>(v);
    array_at_lft__upcast::<T0, T1>(ptr, cap);
    Buf_upcast::<T0, T1, A0, A1>(v);
    close Buf_own::<T1, A1>(t, upcast(v));
}

lem Buf_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(Buf<T, A>)) == true &*& Buf_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Buf_own::<T, A>(t1, v);
{
    // Buf holds a raw pointer, so it is not Send.
    assert is_Send(typeid(Buf<T, A>)) == false;
}

lem Buf_drop<T, A>()
    req Buf_own::<T, A>(?t, ?v);
    ens Inner_own::<A>(t, v.inner);
{
    open Buf_own::<T, A>(t, v);
    open Buf_pred::<T, A>(t, v, _, _, _);
    leak array_at_lft_(_, _, _, _);
    close Inner_own::<A>(t, v.inner);
}

fix upcast_list<T0, T1>(xs: list<T0>) -> list<T1> {
    match xs {
        nil => nil,
        cons(x, xs0) => cons(upcast::<T0, T1>(x), upcast_list::<T0, T1>(xs0))
    }
}

// Initialised memory at a supertype, by induction on points_to_at_lft_upcast.
lem array_at_lft_upcast<T0, T1>(vs: list<T0>, p: *T0)
    req is_subtype_of::<T0, T1>() == true &*& array_at_lft::<T0>(?k, p, ?n, vs);
    ens array_at_lft::<T1>(k, p as *T1, n, upcast_list::<T0, T1>(vs));
{
    match vs {
        nil => {
            open array_at_lft::<T0>(k, p, n, vs);
            close array_at_lft::<T1>(k, p as *T1, 0, nil);
        }
        cons(v, vs0) => {
            open array_at_lft::<T0>(k, p, n, vs);
            subtype_layout::<T0, T1>();
            points_to_at_lft_upcast::<T0, T1>(p);
            array_at_lft_upcast::<T0, T1>(vs0, p + 1);
            close array_at_lft::<T1>(k, p as *T1, n, upcast_list::<T0, T1>(vs));
        }
    }
}

lem foreach_own_mono<T0, T1>(vs: list<T0>, t: thread_id_t)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& foreach(vs, own::<T0>(t)) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& foreach(upcast_list::<T0, T1>(vs), own::<T1>(t));
{
    match vs {
        nil => {
            open foreach(vs, own::<T0>(t));
            close foreach(nil, own::<T1>(t));
        }
        cons(x, vs0) => {
            open foreach(vs, own::<T0>(t));
            open own::<T0>(t)(x);
            own_mono::<T0, T1>(t, x);
            close own::<T1>(t)(upcast::<T0, T1>(x));
            foreach_own_mono::<T0, T1>(vs0, t);
            close foreach(upcast_list::<T0, T1>(vs), own::<T1>(t));
        }
    }
}

pred<T, A> <V<T, A>>.own(t, v) =
    Buf_pred(t, v.buf, ?p, ?ptr, ?cap) &*& v.len <= cap &*&
    array_at_lft(buf_lft(p), ptr, v.len, ?elems) &*& foreach(elems, own(t)) &*&
    array_at_lft_(buf_lft(p), ptr + v.len, cap - v.len, _);

lem V_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& V_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& V_own::<T1, A1>(t, V::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) });
{
    open V_own::<T0, A0>(t, v);
    assert Buf_pred::<T0, A0>(t, v.buf, ?p, ?ptr, ?cap) &*& array_at_lft(_, ptr, _, ?elems);
    open Buf_pred::<T0, A0>(t, v.buf, p, ptr, cap);
    close Buf_pred::<T0, A0>(t, v.buf, p, ptr, cap);
    Buf_pred_upcast::<T0, T1, A0, A1>(v.buf);
    V_upcast::<T0, T1, A0, A1>(v);
    upcast_usize(v.len);
    subtype_layout::<T0, T1>();
    array_at_lft_upcast::<T0, T1>(elems, ptr);
    foreach_own_mono::<T0, T1>(elems, t);
    array_at_lft__upcast::<T0, T1>(ptr + v.len, cap - v.len);
    // The same place: T0 and T1 have the same size (subtype_layout).
    assert (ptr + v.len) as *T1 == (ptr as *T1) + v.len;
    close V_own::<T1, A1>(t, upcast(v));
}

lem V_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(V<T, A>)) == true &*& V_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& V_own::<T, A>(t1, v);
{
    // V holds a raw pointer, so it is not Send.
    assert is_Send(typeid(V<T, A>)) == false;
}

lem V_drop<T, A>()
    req V_own::<T, A>(?t, ?v);
    ens Buf_own::<T, A>(t, v.buf);
{
    open V_own::<T, A>(t, v);
    assert Buf_pred::<T, A>(t, v.buf, ?p, ?ptr, ?cap);
    leak foreach(_, _);
    array_at_lft_to_array_at_lft_(ptr);
    array_at_lft__join(ptr);
    close Buf_own::<T, A>(t, v.buf);
}

@*/

fn main() {}
