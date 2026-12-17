// A_share_memory (see address_only.rs) for a struct with atomic memory. The proof never has the memory itself, so it uses atomic_points_to_memory.
// The struct O also has an ordinary field, so a reference to it already needs memory, and there is no O_share_memory to prove.
#![allow(dead_code)]
use std::cell::UnsafeCell;
//@ use std::intrinsics::{atomic_points_to, atomic_inv_true};

pub struct A { v: UnsafeCell<u8> }

/*@
pred <A>.own(t, a) = true;

pred_ctor A_content(l: *A)(;) = atomic_points_to::<u8>(&(*l).v as *u8, 1, atomic_inv_true);

pred <A>.share(k, t, l) = is_valid_ref_address(ref_origin(l)) == true &*& [_]frac_borrow(k, A_content(ref_origin(l)));

lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem A_share_full(k: lifetime_t, t: thread_id_t, l: *A)
    req atomic_mask(MaskTop) &*& full_borrow(k, A_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]A_share(k, t, l) &*& [q]lifetime_token(k);
{
    let kl = open_full_borrow_strong_m(k, A_full_borrow_content(t, l), q);
    open A_full_borrow_content(t, l)();
    open A_own(t, _);
    points_to_valid_ref_address(l);
    open_points_to(l);
    open A_v(l, _);
    points_to_limits(&(*l).v);
    div_rem_nonneg(&(*l).v as usize, 1);
    std::intrinsics::close_atomic_points_to_m::<u8>(&(*l).v as *u8, atomic_inv_true);
    {
        pred Ctx() = struct_A_padding(l);
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, A_content(l), kl, A_full_borrow_content(t, l))() {
            open Ctx();
            open A_content(l)();
            std::intrinsics::open_atomic_points_to(&(*l).v as *u8);
            close_points_to(l);
            close A_own(t, *l);
            close A_full_borrow_content(t, l)();
        } {
            close Ctx();
            close A_content(l)();
            close_full_borrow_strong_m(kl, A_full_borrow_content(t, l), A_content(l));
            full_borrow_mono(kl, k, A_content(l));
        }
    }
    full_borrow_into_frac_m(k, A_content(l));
    close A_share(k, t, l);
    leak A_share(k, t, l);
}

lem A_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *A)
    req lifetime_inclusion(k1, k) == true &*& [_]A_share(k, t, l);
    ens [_]A_share(k1, t, l);
{
    open A_share(k, t, l);
    frac_borrow_mono(k, k1, A_content(ref_origin(l)));
    close A_share(k1, t, l);
    leak A_share(k1, t, l);
}

lem init_ref_A(p: *A)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]A_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]A_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open A_share(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    close_ref_initialized_A(p, 1);
    close A_share(k, t, p);
    leak A_share(k, t, p);
    close ref_initialized_::<A>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}

lem A_share_memory(k: lifetime_t, t: thread_id_t, l: *A)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]A_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).v) } else { false } };
{
    open A_share(k, t, l);
    open_frac_borrow_m(k, A_content(ref_origin(l)), q);
    open [?f]A_content(ref_origin(l))();
    let v = &(*ref_origin(l)).v;
    std::intrinsics::atomic_points_to_memory(v as *u8);
    close exists(true);
    close place_has_memory(v);
    close field_has_memory(v);
    close exists::<i32>(1);
    leak atomic_mask(_) &*& thread_token(_) &*& close_frac_borrow_token(_, _, _, _);
}
@*/

pub struct O { n: u8, v: UnsafeCell<u8> }
//@ pred <O>.own(t, o) = true;
//@ pred <O>.share(k, t, l) = [_]frac_borrow(k, ref_initialized_(l)) &*& [_]exists(t);

/*@
lem O_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *O)
    req lifetime_inclusion(k1, k) == true &*& [_]O_share(k, t, l);
    ens [_]O_share(k1, t, l);
{
    assume(false);
}

lem O_share_full(k: lifetime_t, t: thread_id_t, l: *O)
    req atomic_mask(MaskTop) &*& full_borrow(k, O_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]O_share(k, t, l) &*& [q]lifetime_token(k);
{
    assume(false);
}

lem init_ref_O(p: *O)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]O_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]O_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}
@*/

fn main() {}
