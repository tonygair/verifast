// SOUNDNESS (G258). All bytes of S are in an UnsafeCell, and S has a share of its own. So the lemma S_share_memory has to be there: see address_only.rs.
#![allow(dead_code)]
use std::cell::UnsafeCell;
pub struct S { v: UnsafeCell<u64> } //~should_fail
//@ pred <S>.own(t, s) = true;
//@ pred <S>.share(k, t, l) = is_valid_ref_address(ref_origin(l)) == true;

/*@
lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem S_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *S)
    req lifetime_inclusion(k1, k) == true &*& [_]S_share(k, t, l);
    ens [_]S_share(k1, t, l);
{
    open S_share(k, t, l);
    close S_share(k1, t, l);
    leak S_share(k1, t, l);
}

lem S_share_full(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& full_borrow(k, S_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]S_share(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, S_full_borrow_content(t, l));
    open S_full_borrow_content(t, l)();
    points_to_valid_ref_address(l);
    close S_full_borrow_content(t, l)();
    close_full_borrow_m(S_full_borrow_content(t, l));
    leak full_borrow(_, _);
    close S_share(k, t, l);
    leak S_share(k, t, l);
}

lem init_ref_S(p: *S)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]S_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]S_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open S_share(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    close_ref_initialized_S(p, 1);
    close S_share(k, t, p);
    leak S_share(k, t, p);
    close ref_initialized_::<S>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}
@*/

fn main() {}
