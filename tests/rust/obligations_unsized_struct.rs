// See obligations_unsized.rs. Here the struct itself is unsized if T is. The proof of Tail_share_full is complete, but it is for Sized T only: for those, the share predicate is
// true, because the pointer of a NonNull<T> has no metadata. (The PhantomData makes Tail invariant in T, so there is less to prove.)
use std::marker::PhantomData;

pub struct Tail<T: ?Sized> { n: PhantomData<*mut T>, x: T }

/*@

pred<T> <Tail<T>>.share(k, t, l) = (std::ptr::NonNull::new::<T>(l as *T).as_ptr() as pointer).metadata == pointer_metadata_none;

lem Tail_share_mono<T: ?Sized>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Tail<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]Tail_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]Tail_share::<T>(k1, t, l);
{
    open Tail_share::<T>(k, t, l);
    close Tail_share::<T>(k1, t, l);
    leak Tail_share::<T>(k1, t, l);
}

lem Tail_share_full<T>(k: lifetime_t, t: thread_id_t, l: *Tail<T>) //~should_fail
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, Tail_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]Tail_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{
    leak full_borrow(_, _);
    std::ptr::NonNull_Sized_as_ptr::<T>(std::ptr::NonNull::new::<T>(l as *T));
    close Tail_share::<T>(k, t, l);
    leak Tail_share::<T>(k, t, l);
}

lem init_ref_Tail<T: ?Sized>(p: *Tail<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Tail_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Tail_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // Doesn't matter here
}

@*/

fn main() {}
