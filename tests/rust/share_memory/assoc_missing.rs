// SOUNDNESS (G258). As generic_missing.rs, with an associated type instead of a type parameter: it can be a struct with an UnsafeCell. So W_share_memory has to
// be there. The other lemmas are assumed.
#![allow(dead_code)]
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
pub trait Tr { type A; }
pub struct W<T: Tr> { v: ManuallyDrop<T::A>, m: PhantomData<*mut T> } //~should_fail
/*@
pred<T> <W<T>>.own(t, w) = true;
pred<T> <W<T>>.share(k, t, l) = true;

lem W_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *W<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]W_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]W_share::<T>(k1, t, l);
{ assume(false); }

lem W_share_full<T>(k: lifetime_t, t: thread_id_t, l: *W<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, W_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]W_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_W<T>(p: *W<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]W_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]W_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<W<T>>(p));
{ assume(false); }
@*/
fn main() {}
