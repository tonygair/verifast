// SOUNDNESS (G373). share_Freeze_begin (T8), with is_Freeze from a `T: Freeze` bound.
// D is a plain struct with a private field and no share of its own. Its default share was `true`, so init_ref_share::<D> made ref_initialized without a read.
// Now the default share has shareable_place, which init_ref_F cannot get.
// F<X> has an X in it, and its share is that of a Cell: a nonatomic borrow of the full permission. It is only for X = D (the typeid equality). init_ref_F gets
// the evidence for its field from init_ref_share_m::<X>, so it needs no read of the memory.
// There is no UnsafeCell, so rustc says F<D>: Freeze. T8 gives F's share and a read of the same bytes: together more than the full permission.
#![feature(freeze)]
#![allow(dead_code)]
use std::alloc::{alloc, handle_alloc_error, Layout};
use std::marker::{Freeze, PhantomData};
use std::mem::ManuallyDrop;

pub struct D { b: u8 }
//@ pred <D>.own(t, v) = true;

pub struct F<X> { v: ManuallyDrop<X>, m: PhantomData<*mut X> }
/*@
pred<X> <F<X>>.own(t, s) = typeid(X) == typeid(D);

pred<X> <F<X>>.share(k, t, l) = typeid(X) == typeid(D) &*&
    [_]nonatomic_borrow(k, t, MaskTop, F_full_borrow_content::<X>(t, ref_origin(l)));

lem F_share_mono<X>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *F<X>)
    req type_interp::<X>() &*& lifetime_inclusion(k1, k) == true &*& [_]F_share::<X>(k, t, l);
    ens type_interp::<X>() &*& [_]F_share::<X>(k1, t, l);
{
    open F_share::<X>(k, t, l);
    nonatomic_borrow_mono(k, k1, t, MaskTop, F_full_borrow_content::<X>(t, ref_origin(l)));
    close F_share::<X>(k1, t, l);
    leak F_share::<X>(k1, t, l);
}

lem F_share_full<X>(k: lifetime_t, t: thread_id_t, l: *F<X>)
    req type_interp::<X>() &*& atomic_mask(MaskTop) &*& full_borrow(k, F_full_borrow_content::<X>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<X>() &*& atomic_mask(MaskTop) &*& [_]F_share::<X>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, F_full_borrow_content::<X>(t, l));
    open F_full_borrow_content::<X>(t, l)();
    open F_own::<X>(t, ?s);
    close F_own::<X>(t, s);
    close F_full_borrow_content::<X>(t, l)();
    close_full_borrow_m(F_full_borrow_content::<X>(t, l));
    full_borrow_into_nonatomic_borrow_m(k, t, MaskTop, F_full_borrow_content::<X>(t, l));
    close F_share::<X>(k, t, l);
    leak F_share::<X>(k, t, l);
}

lem init_ref_F<X>(p: *F<X>)
    req type_interp::<X>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]F_share::<X>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<X>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]F_share::<X>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open F_share::<X>(k, t, x);
    ref_init_perm_inv();
    close F_share::<X>(k, t, p);
    leak F_share::<X>(k, t, p);
    open_ref_init_perm_F::<X>(p);
    close <D>.share(k, t, &(*x).v as *D); //~should_fail
    leak <D>.share(k, t, &(*x).v as *D);
    init_ref_share_m::<X>(k, t, &(*p).v);
    produce_lem_ptr_chunk implies_frac(ref_initialized_::<X>(&(*p).v), ref_initialized_::<F<X>>(p))() {
        open [?f]ref_initialized_::<X>(&(*p).v)();
        close_ref_initialized_F::<X>(p, f);
        close [f]ref_initialized_::<F<X>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_::<F<X>>(p), ref_initialized_::<X>(&(*p).v))() {
            open [?f]ref_initialized_::<F<X>>(p)();
            open_ref_initialized_F::<X>(p);
            close [f]ref_initialized_::<X>(&(*p).v)();
        } {
            frac_borrow_implies(k, ref_initialized_::<X>(&(*p).v), ref_initialized_::<F<X>>(p));
        }
    }
}

lem F_share_memory<X>(k: lifetime_t, t: thread_id_t, l: *F<X>)
    req type_interp::<X>() &*& atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]F_share::<X>(k, t, l);
    ens type_interp::<X>() &*& exists::<i32>(?i) &*& if i == 0 { place_has_memory(ref_origin(l)) } else { if i == 1 { field_has_memory(&(*ref_origin(l)).v) } else { false } };
{
    open F_share::<X>(k, t, l);
    open thread_token(t);
    open_nonatomic_borrow_m(k, t, MaskTop, q);
    open F_full_borrow_content::<X>(t, ref_origin(l))();
    close exists(false);
    close place_has_memory(ref_origin(l));
    close exists::<i32>(0);
    leak atomic_mask(_) &*& close_nonatomic_borrow_token(_, _, _, _, _) &*& F_own::<X>(_, _);
}
@*/

impl F<D> {
    pub fn new() -> F<D> {
        let r = F { v: ManuallyDrop::new(D { b: 1 }), m: PhantomData };
        //@ close F_own::<D>(_t, r);
        r
    }
}

pub unsafe trait IsF: Sized {
    unsafe fn is_f() -> bool;
    //@ req true;
    //@ ens result == (typeid(Self) == typeid(F<D>));
}

unsafe impl IsF for F<D> {
    unsafe fn is_f() -> bool
    //@ req true;
    //@ ens result == (typeid(F<D>) == typeid(F<D>));
    {
        true
    }
}

unsafe fn boom(l: *mut F<D>)
//@ req thread_token(?t) &*& is_Freeze(typeid(F<D>)) == true &*& *l |-> ?v &*& ref_origin(l) == l;
//@ ens false;
{
    //@ let k = begin_lifetime();
    //@ produce_type_interp::<F<D>>();
    //@ close F_own::<D>(t, v);
    //@ share_Freeze_begin::<F<D>>(k, t, l);
    //@ open F_share::<D>(k, t, l);
    //@ open_frac_borrow(k, mk_points_to(l, v), 1/2);
    //@ open [?q]mk_points_to::<F<D>>(l, v)();
    //@ open thread_token(t);
    //@ open_nonatomic_borrow(k, t, MaskTop, 1/2);
    //@ open F_full_borrow_content::<D>(t, l)();
    //@ assert [?r0]points_to::<F<D>>(l, _);
    //@ assert r0 == q;
    //@ assert points_to::<D>(&(*l).v as *D, _);
    //@ open_points_to(&(*l).v as *D);
    //@ open_points_to(l);
    //@ open_points_to(&(*l).v); // F's field v is a ManuallyDrop<D> (G266 stage 5): this opens the field chunk of v.
    //@ points_to_limits(&(*(&(*l).v as *D)).b);
    //@ assert false;
}

pub fn g<T: Freeze + IsF>(x: T) {
    unsafe {
        if T::is_f() {
            let layout = Layout::new::<F<D>>();
            let m = alloc(layout);
            if m.is_null() {
                handle_alloc_error(layout);
            }
            let f = m as *mut F<D>;
            //@ std::alloc::alloc_aligned(m);
            //@ from_u8s_::<F<D>>(f);
            //@ open_points_to_(f);
            // (F's field v is a ManuallyDrop<D>, G266 stage 5: its field chunk is written as it is, without opening it into D's fields.)
            f.write(F { v: ManuallyDrop::new(D { b: 1 }), m: PhantomData });
            //@ close_points_to(f);
            boom(f);
            let n = std::ptr::null::<u8>();
            let _b = *n;
        }
    }
    std::mem::forget(x);
    //@ leak <T>.own(_, _);
}
