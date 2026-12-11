// SOUNDNESS (G258). Out_share_memory is about the share of the field f, and that share says nothing. Out is accepted, but F is not: F_share_memory has to be proved
// too. The other lemmas are assumed. The PhantomData saves the lemmas about Send and Sync.
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::marker::PhantomData;

pub struct F { v: UnsafeCell<u64>, m: PhantomData<*mut u8> }
pub struct Out { f: F, m: PhantomData<*mut u8> }
/*@
pred <F>.own(t, s) = true;
pred <F>.share(k, t, l) = true;
pred <Out>.own(t, s) = true;
pred <Out>.share(k, t, l) = [_](<F>.share)(k, t, &(*l).f);

lem F_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *F)
    req lifetime_inclusion(k1, k) == true &*& [_]F_share(k, t, l);
    ens [_]F_share(k1, t, l);
{ assume(false); }

lem F_share_full(k: lifetime_t, t: thread_id_t, l: *F)
    req atomic_mask(MaskTop) &*& full_borrow(k, F_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]F_share(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_F(p: *F)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]F_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]F_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{ assume(false); }

lem F_share_memory(k: lifetime_t, t: thread_id_t, l: *F)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]F_share(k, t, l);
    ens exists::<i32>(?i) &*& i == 2 &*& field_is_shared(k, t, &(*ref_origin(l)).v);
{
    open F_share(k, t, l);
    close exists(&(*l).v);
    close field_is_shared(k, t, &(*ref_origin(l)).v); //~should_fail
    close exists::<i32>(2);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(_);
}

lem Out_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Out)
    req lifetime_inclusion(k1, k) == true &*& [_]Out_share(k, t, l);
    ens [_]Out_share(k1, t, l);
{ assume(false); }

lem Out_share_full(k: lifetime_t, t: thread_id_t, l: *Out)
    req atomic_mask(MaskTop) &*& full_borrow(k, Out_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]Out_share(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_Out(p: *Out)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Out_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Out_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{ assume(false); }

lem Out_share_memory(k: lifetime_t, t: thread_id_t, l: *Out)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]Out_share(k, t, l);
    ens exists::<i32>(?i) &*& i == 2 &*& field_is_shared(k, t, &(*ref_origin(l)).f);
{
    open Out_share(k, t, l);
    close exists(&(*l).f);
    close field_is_shared(k, t, &(*ref_origin(l)).f);
    close exists::<i32>(2);
    leak atomic_mask(_) &*& thread_token(_) &*& [_]lifetime_token(_);
}
@*/
fn main() {}
