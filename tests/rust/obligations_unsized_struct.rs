// See obligations_unsized.rs. Here the struct itself is unsized if T is. The proof of Tail_share_full is complete, but it is for Sized T only: for those, the share predicate is
// true of any shared Tail, because the pointer of a NonNull<T> has no metadata. (The PhantomData makes Tail invariant in T, so there is less to prove.)
use std::marker::PhantomData;

pub struct Tail<T: ?Sized> { n: PhantomData<*mut T>, x: T }

/*@

// The second part is for Tail_share_memory (G258).
pred_ctor Tail_memory<T>(l: *Tail<T>, v: Tail<T>)(;) = *l |-> v;

pred<T> <Tail<T>>.share(k, t, l) = (std::ptr::NonNull::new::<T>(l as *T).as_ptr() as pointer).metadata == pointer_metadata_none &*&
    exists::<Tail<T>>(?v) &*& [_]frac_borrow(k, Tail_memory::<T>(ref_origin(l), v));

lem Tail_share_mono<T: ?Sized>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Tail<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]Tail_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]Tail_share::<T>(k1, t, l);
{
    open Tail_share::<T>(k, t, l);
    open exists::<Tail<T>>(?v);
    frac_borrow_mono(k, k1, Tail_memory::<T>(ref_origin(l), v));
    close exists::<Tail<T>>(v);
    close Tail_share::<T>(k1, t, l);
    leak Tail_share::<T>(k1, t, l);
}

lem Tail_share_full<T>(k: lifetime_t, t: thread_id_t, l: *Tail<T>) //~should_fail
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, Tail_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]Tail_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{
    let kl = open_full_borrow_strong_m(k, Tail_full_borrow_content::<T>(t, l), q);
    open Tail_full_borrow_content::<T>(t, l)();
    assert *l |-> ?v;
    close Tail_memory::<T>(l, v)();
    {
        pred Ctx() = Tail_own::<T>(t, v);
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, Tail_memory::<T>(l, v), kl, Tail_full_borrow_content::<T>(t, l))() {
            open Ctx();
            open Tail_memory::<T>(l, v)();
            close Tail_full_borrow_content::<T>(t, l)();
        } {
            close Ctx();
            close_full_borrow_strong_m(kl, Tail_full_borrow_content::<T>(t, l), Tail_memory::<T>(l, v));
            full_borrow_mono(kl, k, Tail_memory::<T>(l, v));
        }
    }
    full_borrow_into_frac_m(k, Tail_memory::<T>(l, v));
    std::ptr::NonNull_Sized_as_ptr::<T>(std::ptr::NonNull::new::<T>(l as *T));
    close exists::<Tail<T>>(v);
    close Tail_share::<T>(k, t, l);
    leak Tail_share::<T>(k, t, l);
}

lem init_ref_Tail<T: ?Sized>(p: *Tail<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Tail_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Tail_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // Doesn't matter here
}

// From the share, the memory can be reached (G258).
lem Tail_share_memory<T: ?Sized>(k: lifetime_t, t: thread_id_t, l: *Tail<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]Tail_share::<T>(k, t, l);
    ens type_interp::<T>() &*& exists::<i32>(0) &*& place_has_memory(ref_origin(l));
{
    open Tail_share::<T>(k, t, l);
    open exists::<Tail<T>>(?v);
    open_frac_borrow_m(k, Tail_memory::<T>(ref_origin(l), v), q);
    open [?f]Tail_memory::<T>(ref_origin(l), v)();
    open [f]points_to(ref_origin(l), v);
    close exists(false);
    close place_has_memory(ref_origin(l));
    close exists::<i32>(0);
    leak atomic_mask(_) &*& thread_token(_) &*& close_frac_borrow_token(_, _, _, _);
}

@*/

fn main() {}
