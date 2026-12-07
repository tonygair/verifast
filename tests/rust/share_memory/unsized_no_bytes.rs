// SOUNDNESS (G258). U can be unsized. Then size_of says nothing about its field v, so U_share_memory cannot say that v has no bytes. The same lemma is accepted
// for a T that always has a size. The other lemmas are assumed.
#![allow(dead_code)]
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
pub struct U<T: ?Sized> { m: PhantomData<*mut T>, v: ManuallyDrop<T> } //~should_fail
/*@
pred<T> <U<T>>.own(t, w) = std::mem::size_of::<T>() == 0;
pred<T> <U<T>>.share(k, t, l) = std::mem::size_of::<T>() == 0;

lem U_share_mono<T: ?Sized>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *U<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]U_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]U_share::<T>(k1, t, l);
{ assume(false); }

lem U_share_full<T: ?Sized>(k: lifetime_t, t: thread_id_t, l: *U<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, U_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]U_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_U<T: ?Sized>(p: *U<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]U_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]U_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<U<T>>(p));
{ assume(false); }

lem U_share_memory<T: ?Sized>(k: lifetime_t, t: thread_id_t, l: *U<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]U_share::<T>(k, t, l);
    ens type_interp::<T>() &*& exists::<i32>(?i) &*& i == 3 &*& field_has_no_bytes(&(*ref_origin(l)).v);
{
    open U_share::<T>(k, t, l);
    close field_has_no_bytes(&(*ref_origin(l)).v);
    close exists::<i32>(3);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(_);
}
@*/
fn main() {}
