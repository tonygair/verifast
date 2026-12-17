// See obligations_unsized.rs. Honest structs with `T: ?Sized`: the proofs don't depend on whether T is Sized.
use std::marker::PhantomData;
use std::ptr::NonNull;

pub struct Raw<T: ?Sized> { p: *const T, n: usize }
unsafe impl<T: ?Sized> Send for Raw<T> {}
pub struct Nn<T: ?Sized> { p: NonNull<T> }
pub struct Re<'a, T: ?Sized> { p: &'a T }
pub struct Mark<T: ?Sized> { n: usize, m: PhantomData<T> }

/*@

pred<T> <Raw<T>>.own(t, v) = exists(t);
lem Raw_own_mono<T0: ?Sized, T1: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Raw_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Raw_own::<T1>(t, Raw::<T1> { p: v.p as *T1, n: upcast(v.n) });
{ open Raw_own::<T0>(t, v); close Raw_own::<T1>(t, Raw::<T1> { p: v.p as *T1, n: upcast(v.n) }); }
lem Raw_send<T: ?Sized>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(Raw<T>)) == true &*& Raw_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& Raw_own::<T>(t1, v);
{ open Raw_own::<T>(t0, v); open exists(_); close exists(t1); close Raw_own::<T>(t1, v); }

pred<T> <Nn<T>>.own(t, v) = true;
lem Nn_own_mono<T0: ?Sized, T1: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Nn_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Nn_own::<T1>(t, Nn::<T1> { p: upcast(v.p) });
{ open Nn_own::<T0>(t, v); close Nn_own::<T1>(t, Nn::<T1> { p: upcast(v.p) }); }

pred<'a, T> <Re<'a, T>>.own(t, v) = true;
lem Re_own_mono<'a0, 'a1, T0: ?Sized, T1: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Re_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Re_own::<'a1, T1>(t, Re::<'a1, T1> { p: v.p as *T1 });
{ open Re_own::<'a0, T0>(t, v); close Re_own::<'a1, T1>(t, Re::<'a1, T1> { p: v.p as *T1 }); }

pred<T> <Mark<T>>.own(t, v) = v.n <= 10;
lem Mark_own_mono<T0: ?Sized, T1: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Mark_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Mark_own::<T1>(t, Mark::<T1> { n: upcast(v.n) });
{ open Mark_own::<T0>(t, v); upcast_usize(v.n); close Mark_own::<T1>(t, Mark::<T1> { n: upcast(v.n) }); }

@*/

fn main() {}
