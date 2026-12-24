// verifast_options{ignore_unwind_paths}
// ATTACK R3-c: a type whose bytes are all in an UnsafeCell, with a share defined by the program: a valid address, and half of the
// memory lent for k with some content `o` that may be "uninitialized" (none). All lemmas VeriFast asks for are proved here
// (share_mono, share_full, init_ref, share_memory, as in tests/rust/share_memory/atomic_ok.rs). R3 takes the share as proof that
// the T is initialized. Here the content is none, and assume_init_ref is called on it: undefined behaviour by core's docs.
// If `uninit_ref` verifies, R3 is stronger than core.
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::mem::MaybeUninit;

pub struct B { v: UnsafeCell<u8> }

/*@
pred <B>.own(t, b) = true;

pred_ctor B_mem(l: *B, o: option<u8>)(;) = [1/2]points_to_(&(*l).v, o);

pred <B>.share(k, t, l) = is_valid_ref_address(ref_origin(l)) == true &*& [_]exists::<option<u8>>(?o) &*& [_]frac_borrow(k, B_mem(ref_origin(l), o));

lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem B_share_full(k: lifetime_t, t: thread_id_t, l: *B)
    req atomic_mask(MaskTop) &*& full_borrow(k, B_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]B_share(k, t, l) &*& [q]lifetime_token(k);
{
    let kl = open_full_borrow_strong_m(k, B_full_borrow_content(t, l), q);
    open B_full_borrow_content(t, l)();
    open B_own(t, ?b);
    points_to_valid_ref_address(l);
    open_points_to(l);
    let vv = (*l).v;
    close exists::<option<u8>>(some(vv));
    leak exists(some(vv));
    {
        pred Ctx() = struct_B_padding(l) &*& [1/2]points_to_(&(*l).v, some(vv));
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, B_mem(l, some(vv)), kl, B_full_borrow_content(t, l))() {
            open Ctx();
            open B_mem(l, some(vv))();
            close_points_to(l);
            close B_own(t, *l);
            close B_full_borrow_content(t, l)();
        } {
            close Ctx();
            close B_mem(l, some(vv))();
            close_full_borrow_strong_m(kl, B_full_borrow_content(t, l), B_mem(l, some(vv)));
            full_borrow_mono(kl, k, B_mem(l, some(vv)));
        }
    }
    full_borrow_into_frac_m(k, B_mem(l, some(vv)));
    close B_share(k, t, l);
    leak B_share(k, t, l);
}

lem B_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *B)
    req lifetime_inclusion(k1, k) == true &*& [_]B_share(k, t, l);
    ens [_]B_share(k1, t, l);
{
    open B_share(k, t, l);
    assert [_]exists::<option<u8>>(?o);
    frac_borrow_mono(k, k1, B_mem(ref_origin(l), o));
    close B_share(k1, t, l);
    leak B_share(k1, t, l);
}

lem init_ref_B(p: *B)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]B_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]B_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open B_share(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    close_ref_initialized_B(p, 1);
    close B_share(k, t, p);
    leak B_share(k, t, p);
    close ref_initialized_::<B>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}

lem B_share_memory(k: lifetime_t, t: thread_id_t, l: *B)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]B_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).v) } else { false } };
{
    open B_share(k, t, l);
    assert [_]exists::<option<u8>>(?o);
    open_frac_borrow_m(k, B_mem(ref_origin(l), o), q);
    open [?f]B_mem(ref_origin(l), o)();
    let v = &(*ref_origin(l)).v;
    close exists(false);
    close place_has_memory(v);
    close field_has_memory(v);
    close exists::<i32>(1);
    leak atomic_mask(_) &*& thread_token(_) &*& close_frac_borrow_token(_, _, _, _);
}
@*/

// The caller has half of the UnsafeCell's memory, uninitialized (none), and lends it for k.
unsafe fn uninit_ref<'a>(m: *const MaybeUninit<B>) -> &'a B
//@ req thread_token(?t) &*& [?q]lifetime_token(?k) &*& [?g]ref_initialized(m) &*& is_valid_ref_address(ref_origin(m as *B)) == true &*& B_mem(ref_origin(m as *B), none)();
//@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == m as *B &*& [g]ref_initialized(result) &*& std::mem::ref_MaybeUninit_token::<B>(m, g);
{
    //@ borrow(k, B_mem(ref_origin(m as *B), none));
    //@ leak borrow_end_token(_, _);
    //@ full_borrow_into_frac(k, B_mem(ref_origin(m as *B), none));
    //@ close exists::<option<u8>>(none);
    //@ leak exists(none);
    //@ close B_share(k, t, m as *B);
    //@ leak B_share(k, t, m as *B);
    //@ reborrow_ref_(m);
    unsafe { (&*m).assume_init_ref() } //~contract_assume_init_ref__shared
}

fn main() {}
