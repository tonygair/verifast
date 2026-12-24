// SOUNDNESS (G258). `slice::from_raw_parts` for an element type that is or has an UnsafeCell. Its contract asks for slice_ref_initialized,
// which does not show that the memory of such elements is there: ref_initialized of K can be closed from K's share, without the memory.
// So VeriFast checks such a call against std::slice::from_raw_parts_cells, which also asks for the memory, as `&*p` does
// (unsafecell_array_ref_freed.rs). K has a share like that of Cell: a nonatomic borrow of the memory.
#![allow(dead_code)]
use std::alloc::{alloc, dealloc, handle_alloc_error, Layout};
use std::cell::UnsafeCell;
pub struct K { v: UnsafeCell<u64> }
//@ pred <K>.own(t, s) = true;
/*@
pred <K>.share(k, t, l) = is_valid_ref_address(l) == true &*&
    [_]nonatomic_borrow(k, t, MaskTop, <K>.full_borrow_content(t, ref_origin(l)));
@*/
pub struct Outer { pub c: K }
// No UnsafeCell: the contract of from_raw_parts is unchanged.
pub struct P { v: u64 }
//@ pred <P>.own(t, s) = true;

/*@
lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true &*& object_pointer_within_limits(p, std::mem::size_of::<T>()) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem K_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *K)
    req lifetime_inclusion(k1, k) == true &*& [_]K_share(k, t, l);
    ens [_]K_share(k1, t, l);
{
    open K_share(k, t, l);
    nonatomic_borrow_mono(k, k1, t, MaskTop, <K>.full_borrow_content(t, ref_origin(l)));
    close K_share(k1, t, l);
    leak K_share(k1, t, l);
}

lem K_share_full(k: lifetime_t, t: thread_id_t, l: *K)
    req atomic_mask(MaskTop) &*& full_borrow(k, K_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]K_share(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, K_full_borrow_content(t, l));
    open K_full_borrow_content(t, l)();
    points_to_valid_ref_address(l);
    close K_full_borrow_content(t, l)();
    close_full_borrow_m(K_full_borrow_content(t, l));
    full_borrow_into_nonatomic_borrow_m(k, t, MaskTop, K_full_borrow_content(t, l));
    close K_share(k, t, l);
    leak K_share(k, t, l);
}

lem init_ref_K(p: *K)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]K_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]K_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open K_share(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    ref_origin_min_addr((x as pointer).provenance);
    ref_origin_max_addr((x as pointer).provenance);
    close_ref_initialized_K(p, 1);
    close K_share(k, t, p);
    leak K_share(k, t, p);
    close ref_initialized_::<K>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}

lem K_share_memory(k: lifetime_t, t: thread_id_t, l: *K)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]K_share(k, t, l);
    ens exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).v) } else { false } };
{
    open K_share(k, t, l);
    open thread_token(t);
    open_nonatomic_borrow_m(k, t, MaskTop, q);
    open K_full_borrow_content(t, ref_origin(l))();
    close exists(false);
    close place_has_memory(ref_origin(l));
    close exists::<i32>(0);
    leak atomic_mask(_) &*& close_nonatomic_borrow_token(_, _, _, _, _) &*& K_own(_, _);
}
@*/

// Free first, then make the slice from K's share, which survives (attack a5).
unsafe fn after_free<'a>(o: *mut K, layout: Layout)
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& ref_origin(o) == o &*& *o |-> ?v &*&
        std::alloc::alloc_block(o as *u8, layout) &*& layout.size() == std::mem::size_of::<K>() &*& slice_ptr_valid::<K>(o, 1) == true; @*/
//@ ens true;
{
    //@ points_to_valid_ref_address(o);
    //@ close <K>.own(t, v);
    //@ close_full_borrow_content::<K>(t, o);
    //@ borrow('a, <K>.full_borrow_content(t, o));
    //@ leak borrow_end_token(_, _);
    //@ produce_type_interp::<K>();
    //@ share_full_borrow::<K>('a, t, o);
    //@ open <K>.share('a, t, o);
    //@ open thread_token(t);
    //@ open_nonatomic_borrow('a, t, MaskTop, q/2);
    //@ open K_full_borrow_content(t, ref_origin(o))();
    //@ leak <K>.own(_, _) &*& close_nonatomic_borrow_token(_, _, _, _, _);
    //@ to_u8s_::<K>(o);
    dealloc(o as *mut u8, layout);
    //@ close <K>.share('a, t, o);
    //@ leak <K>.share('a, t, o);
    //@ let r = precreate_slice_ref::<K>(o, 1);
    //@ open slice_ref_init_perm::<K>(r, o, 1);
    //@ open slice_ref_init_perm::<K>(r + 1, o + 1, 0);
    //@ init_ref_share::<K>('a, t, r);
    //@ leak type_interp::<K>();
    //@ open_frac_borrow('a, ref_initialized_(r), q/4);
    //@ open [?f]ref_initialized_::<K>(r)();
    //@ close [f]slice_ref_initialized::<K>(r + 1, 0);
    //@ close [f]slice_ref_initialized::<K>(r, 1);
    let _s: &[K] = std::slice::from_raw_parts(o, 1); //~should_fail
    //@ leak [_]slice_ref_initialized::<K>(_, _) &*& [_]lifetime_token(_) &*& close_frac_borrow_token(_, _, _, _);
}

// Nested UnsafeCell, given only Outer's share and a token (attack a7): the memory may already be freed.
unsafe fn nested_share_only<'a>(p: *const Outer)
//@ req [?q]lifetime_token('a) &*& [_](<Outer>.share)('a, ?t, p) &*& slice_ptr_valid::<Outer>(p, 1) == true &*& ref_origin(p) == p;
//@ ens [q]lifetime_token('a);
{
    //@ let r = precreate_slice_ref::<Outer>(p, 1);
    //@ open slice_ref_init_perm::<Outer>(r, p, 1);
    //@ open slice_ref_init_perm::<Outer>(r + 1, p + 1, 0);
    //@ produce_type_interp::<Outer>();
    //@ init_ref_share::<Outer>('a, t, r);
    //@ leak type_interp::<Outer>();
    //@ open_frac_borrow('a, ref_initialized_(r), q/2);
    //@ open [?f]ref_initialized_::<Outer>(r)();
    //@ close [f]slice_ref_initialized::<Outer>(r + 1, 0);
    //@ close [f]slice_ref_initialized::<Outer>(r, 1);
    let _s: &[Outer] = std::slice::from_raw_parts(p, 1); //~should_fail
    //@ open [f]slice_ref_initialized::<Outer>(r, 1);
    //@ open [f]slice_ref_initialized::<Outer>(r + 1, 0);
    //@ close [f]ref_initialized_::<Outer>(r)();
    //@ close_frac_borrow(f, ref_initialized_(r));
}

// Control: the same with a fraction of the memory. It passes, and the memory is given back.
unsafe fn nested_with_memory<'a>(p: *const Outer)
/*@ req [?q]lifetime_token('a) &*& [_](<Outer>.share)('a, ?t, p) &*& slice_ptr_valid::<Outer>(p, 1) == true &*& ref_origin(p) == p &*&
        [?g]p[..1] |-?-> ?vs; @*/
//@ ens [q]lifetime_token('a) &*& [g]p[..1] |-?-> vs;
{
    //@ let r = precreate_slice_ref::<Outer>(p, 1);
    //@ open slice_ref_init_perm::<Outer>(r, p, 1);
    //@ open slice_ref_init_perm::<Outer>(r + 1, p + 1, 0);
    //@ produce_type_interp::<Outer>();
    //@ init_ref_share::<Outer>('a, t, r);
    //@ leak type_interp::<Outer>();
    //@ open_frac_borrow('a, ref_initialized_(r), q/2);
    //@ open [?f]ref_initialized_::<Outer>(r)();
    //@ close [f]slice_ref_initialized::<Outer>(r + 1, 0);
    //@ close [f]slice_ref_initialized::<Outer>(r, 1);
    let s: &[Outer] = std::slice::from_raw_parts(p, 1);
    //@ assert s.len() == 1;
    //@ open [f]slice_ref_initialized::<Outer>(r, 1);
    //@ open [f]slice_ref_initialized::<Outer>(r + 1, 0);
    //@ close [f]ref_initialized_::<Outer>(r)();
    //@ close_frac_borrow(f, ref_initialized_(r));
}

// Control: K itself, with a fraction of the memory (the a5 shape while the memory is there). It passes.
unsafe fn cell_with_memory<'a>(p: *const K)
/*@ req [?q]lifetime_token('a) &*& [_](<K>.share)('a, ?t, p) &*& slice_ptr_valid::<K>(p, 1) == true &*& ref_origin(p) == p &*&
        [?g]p[..1] |-?-> ?vs; @*/
//@ ens [q]lifetime_token('a) &*& [g]p[..1] |-?-> vs;
{
    //@ let r = precreate_slice_ref::<K>(p, 1);
    //@ open slice_ref_init_perm::<K>(r, p, 1);
    //@ open slice_ref_init_perm::<K>(r + 1, p + 1, 0);
    //@ produce_type_interp::<K>();
    //@ init_ref_share::<K>('a, t, r);
    //@ leak type_interp::<K>();
    //@ open_frac_borrow('a, ref_initialized_(r), q/2);
    //@ open [?f]ref_initialized_::<K>(r)();
    //@ close [f]slice_ref_initialized::<K>(r + 1, 0);
    //@ close [f]slice_ref_initialized::<K>(r, 1);
    let s: &[K] = std::slice::from_raw_parts(p, 1);
    //@ assert s.len() == 1;
    //@ open [f]slice_ref_initialized::<K>(r, 1);
    //@ open [f]slice_ref_initialized::<K>(r + 1, 0);
    //@ close [f]ref_initialized_::<K>(r)();
    //@ close_frac_borrow(f, ref_initialized_(r));
}

// Control: no UnsafeCell. The share is enough, as before.
unsafe fn plain_share_only<'a>(p: *const P)
//@ req [?q]lifetime_token('a) &*& [_](<P>.share)('a, ?t, p) &*& slice_ptr_valid::<P>(p, 1) == true &*& ref_origin(p) == p;
//@ ens [q]lifetime_token('a);
{
    //@ let r = precreate_slice_ref::<P>(p, 1);
    //@ open slice_ref_init_perm::<P>(r, p, 1);
    //@ open slice_ref_init_perm::<P>(r + 1, p + 1, 0);
    //@ produce_type_interp::<P>();
    //@ init_ref_share::<P>('a, t, r);
    //@ leak type_interp::<P>();
    //@ open_frac_borrow('a, ref_initialized_(r), q/2);
    //@ open [?f]ref_initialized_::<P>(r)();
    //@ close [f]slice_ref_initialized::<P>(r + 1, 0);
    //@ close [f]slice_ref_initialized::<P>(r, 1);
    let s: &[P] = std::slice::from_raw_parts(p, 1);
    //@ assert s.len() == 1;
    //@ open [f]slice_ref_initialized::<P>(r, 1);
    //@ open [f]slice_ref_initialized::<P>(r + 1, 0);
    //@ close [f]ref_initialized_::<P>(r)();
    //@ close_frac_borrow(f, ref_initialized_(r));
}

fn main() {}
