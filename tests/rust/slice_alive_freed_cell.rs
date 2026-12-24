// `[T]::iter`, `[T]::is_empty` (SliceShared) and the methods of slice::Iter (OwnerAccess) ask for evidence that the elements are
// still there. A share of the slice and a part of the lifetime's token are not that evidence for every T: K below is a Cell-like
// type whose share is a nonatomic borrow of its memory, made the standard way (share_full_borrow) from real memory. Unsafe code
// opens the borrow, never closes it, and frees the memory; the share and the token remain (dangling_share). Each of the attacks
// then asks for the evidence for the freed element, and each is refused: what is missing is a borrow for 'a of the element's
// memory (std::slice::elems_frac_borrowed), which no one can have after the memory is freed.
// K and its lemmas are those of unsafecell_array_ref_freed.rs.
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
pub struct WithArray { a: [Outer; 1] }
//@ pred <WithArray>.own(t, s) = true;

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

// The state after the free is reachable (this function verifies): a slice of one K whose memory is freed, its share for 'a, and
// half of the token of 'a. (The thread token is spent: it went into the borrow that was never closed.)
unsafe fn dangling_share<'a>(o: *mut K, layout: Layout) -> &'a [K]
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& ref_origin(o) == o &*& *o |-> ?v &*&
        std::alloc::alloc_block(o as *u8, layout) &*& layout.size() == std::mem::size_of::<K>() &*& slice_ptr_valid::<K>(o, 1) == true; @*/
//@ ens [_](<[K]>.share)('a, t, result) &*& result.len() == 1 &*& [q/2]lifetime_token('a);
//@ on_unwind_ens true;
{
    //@ points_to_valid_ref_address(o);
    //@ close <K>.own(t, v);
    //@ close_full_borrow_content::<K>(t, o);
    //@ borrow('a, <K>.full_borrow_content(t, o));
    //@ leak borrow_end_token(_, _);
    //@ produce_type_interp::<K>();
    //@ share_full_borrow::<K>('a, t, o);
    //@ let r = precreate_slice_ref::<K>(o, 1);
    //@ open slice_ref_init_perm::<K>(r, o, 1);
    //@ open slice_ref_init_perm::<K>(r + 1, o + 1, 0);
    //@ init_ref_share::<K>('a, t, r);
    //@ leak type_interp::<K>();
    //@ open_frac_borrow('a, ref_initialized_(r), q/2);
    //@ open [?f]ref_initialized_::<K>(r)();
    //@ close [f]slice_ref_initialized::<K>(r + 1, 0);
    //@ close [f]slice_ref_initialized::<K>(r, 1);
    let s: &[K] = std::slice::from_raw_parts(o, 1);
    //@ open [f]slice_ref_initialized::<K>(r, 1);
    //@ open [f]slice_ref_initialized::<K>(r + 1, 0);
    //@ close [f]ref_initialized_::<K>(r)();
    //@ close_frac_borrow(f, ref_initialized_(r));
    //@ open <K>.share('a, t, o);
    //@ open thread_token(t);
    //@ open_nonatomic_borrow('a, t, MaskTop, q/2);
    //@ open K_full_borrow_content(t, ref_origin(o))();
    //@ leak <K>.own(_, _) &*& close_nonatomic_borrow_token(_, _, _, _, _);
    //@ to_u8s_::<K>(o);
    dealloc(o as *mut u8, layout);
    //@ close array_share::<K>('a, t, strip_pointer_metadata(s as pointer) as *K + 1, 0);
    //@ leak array_share::<K>('a, t, strip_pointer_metadata(s as pointer) as *K + 1, 0);
    //@ close array_share::<K>('a, t, strip_pointer_metadata(s as pointer) as *K, 1);
    //@ close slice_share::<K>()('a, t, s);
    //@ leak slice_share::<K>()('a, t, s);
    s
}

// F1 (the reproducer d1): `s.iter()` on the dangling slice. Refused at SliceShared: no borrow of the memory of the element.
unsafe fn f1_iter_on_freed<'a>(s: &'a [K])
//@ req [_](<[K]>.share)('a, ?t, s) &*& [?q]lifetime_token('a) &*& s.len() == 1 &*& 0 < q;
//@ ens true;
{
    //@ close std::slice::slice_alive::<K>(s as *K, 1, std::slice::SliceShared('a, t, q)); //~should_fail
    let _it = s.iter();
}

// F2: `s.is_empty()` on the dangling slice, the same evidence.
unsafe fn f2_is_empty_on_freed<'a>(s: &'a [K])
//@ req [_](<[K]>.share)('a, ?t, s) &*& [?q]lifetime_token('a) &*& s.len() == 1 &*& 0 < q;
//@ ens true;
{
    //@ close std::slice::slice_alive::<K>(s as *K, 1, std::slice::SliceShared('a, t, q)); //~should_fail
    let _e = s.is_empty();
}

// F3 (the second half of d1): an owned Iter made from the dangling share (iter_own_from_share is proved, and still gives it), then
// lent to `it.next()`. Refused at lend_iter_elems.
unsafe fn f3_lend_freed<'a>(s: &'a [K], it: std::slice::Iter<'a, K>)
//@ req [_](<[K]>.share)('a, ?t, s) &*& [?q]lifetime_token('a) &*& s.len() == 1 &*& it.as_slice() == s;
//@ ens true;
{
    //@ std::slice::iter_own_from_share::<'a, K>(it);
    //@ std::slice::lend_iter_elems::<'a, K>(it); //~should_fail
}

// F4: the same, closing iter_elems_lent by hand.
unsafe fn f4_lent_by_hand<'a>(s: &'a [K], it: std::slice::Iter<'a, K>)
//@ req [_](<[K]>.share)('a, ?t, s) &*& [?q]lifetime_token('a) &*& s.len() == 1 &*& it.as_slice() == s;
//@ ens true;
{
    //@ close std::slice::elems_in_shared_slice::<K>('a, t, s, 0, it.as_slice() as *K, it.as_slice().len());
    //@ close std::slice::iter_elems_lent::<K>('a, t, q, it.as_slice() as *K, it.as_slice().len()); //~should_fail
}

// F5: the borrow of the memory, closed by hand.
unsafe fn f5_borrow_by_hand<'a>(s: &'a [K])
//@ req [_](<[K]>.share)('a, ?t, s) &*& s.len() == 1;
//@ ens true;
{
    //@ close std::slice::elems_frac_borrowed::<K>('a, s as *K, 1); //~should_fail
}

// F6: the whole program of d1: alloc, share, free, then iter at 'static.
unsafe fn f6_whole(o: *mut K, layout: Layout)
/*@ req thread_token(?t) &*& ref_origin(o) == o &*& *o |-> ?v &*&
        std::alloc::alloc_block(o as *u8, layout) &*& layout.size() == std::mem::size_of::<K>() &*& slice_ptr_valid::<K>(o, 1) == true; @*/
//@ ens true;
{
    //@ produce_lifetime_token_static();
    let s = dangling_share/*@::<'static>@*/(o, layout);
    //@ assert [?h]lifetime_token('static) &*& 0 < h;
    //@ close std::slice::slice_alive::<K>(s as *K, 1, std::slice::SliceShared('static, t, h)); //~should_fail
    let _it = s.iter();
}

// F7: with the evidence, the memory cannot be freed. The borrow of a u8's memory for 'a, while 'a is alive, gives out only a part
// of it, and dealloc needs all of it (the reason of control d2).
unsafe fn f7_free_while_borrowed<'a>(o: *mut u8, layout: Layout)
//@ req [?q]lifetime_token('a) &*& *o |-> ?v &*& std::alloc::alloc_block(o, layout) &*& layout.size() == 1;
//@ ens true;
{
    //@ close std::slice::elem_memory::<u8>(o)();
    //@ borrow('a, std::slice::elem_memory::<u8>(o));
    //@ leak borrow_end_token(_, _);
    //@ full_borrow_into_frac('a, std::slice::elem_memory::<u8>(o));
    //@ open_frac_borrow('a, std::slice::elem_memory::<u8>(o), q);
    //@ open [?f]std::slice::elem_memory::<u8>(o)();
    dealloc(o, layout); //~should_fail
}

// (That the lifetime cannot end while SliceShared is out: A22 in slice_alive_ptr_len.rs.)

fn main() {}
