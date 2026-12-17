// SOUNDNESS. Why share_full_borrow_Freeze asks for is_plain_enum and not for is_Freeze. When it asked for is_Freeze, this file was accepted.
// is_Freeze from a `T: Freeze` bound, for a struct of the crate with its own share.
// F is a plain struct: no UnsafeCell, and nobody writes through a shared reference. rustc says F: Freeze. Its share needs the full permission: half in a
// frac_borrow (for references), half in a nonatomic_borrow. F_share_full, F_share_mono and init_ref_F are proven.
// In `g`, the bound gives is_Freeze(typeid(T)), and `T::is_f()` says whether T is F. With is_Freeze, the rule made the share of an F from half of the permission.
// Opening it gave more than the full permission, together with the other half. `g` is safe, so any safe client can call g::<F>.
#![feature(freeze)]
#![allow(dead_code)]
use std::alloc::{alloc, handle_alloc_error, Layout};
use std::marker::Freeze;
pub struct F { v: *mut u8 }
/*@
pred <F>.own(t, s) = true;

pred_ctor half(l: *F)(;) = [1/2](*l |-> ?v);

pred <F>.share(k, t, l) = [_]frac_borrow(k, half(l)) &*& [_]nonatomic_borrow(k, t, MaskTop, half(ref_origin(l)));

lem F_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *F)
    req lifetime_inclusion(k1, k) == true &*& [_]F_share(k, t, l);
    ens [_]F_share(k1, t, l);
{
    open F_share(k, t, l);
    frac_borrow_mono(k, k1, half(l));
    nonatomic_borrow_mono(k, k1, t, MaskTop, half(ref_origin(l)));
    close F_share(k1, t, l);
    leak F_share(k1, t, l);
}

lem F_share_full(k: lifetime_t, t: thread_id_t, l: *F)
    req atomic_mask(MaskTop) &*& full_borrow(k, F_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]F_share(k, t, l) &*& [q]lifetime_token(k);
{
    let k1 = open_full_borrow_strong_m(k, F_full_borrow_content(t, l), q);
    open F_full_borrow_content(t, l)();
    leak F_own(_, _);
    close half(l)();
    close half(l)();
    close sep(half(l), half(l))();
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sep(half(l), half(l)), k1, F_full_borrow_content(t, l))() {
            open Ctx();
            open sep(half(l), half(l))();
            open half(l)();
            open half(l)();
            assert *l |-> ?v;
            close F_own(t, v);
            close F_full_borrow_content(t, l)();
        } {
            close Ctx();
            close_full_borrow_strong_m(k1, F_full_borrow_content(t, l), sep(half(l), half(l)));
        }
    }
    full_borrow_mono(k1, k, sep(half(l), half(l)));
    full_borrow_split_m(k, half(l), half(l));
    full_borrow_into_frac_m(k, half(l));
    full_borrow_into_nonatomic_borrow_m(k, t, MaskTop, half(l));
    close F_share(k, t, l);
    leak F_share(k, t, l);
}

lem init_ref_F(p: *F)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]F_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]F_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open F_share(k, t, x);
    ref_init_perm_inv();
    open_frac_borrow_for_init_ref_lemma(half(x), q);
    open [?fr]half(x)();
    assert [_](*x |-> ?v);
    init_ref_readonly(p, 1/2);
    close [fr/2]half(p)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/4) &*& [fr/4](*x |-> v);
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<F>(Ctx, fr, half(p), p, half(x))() {
            open Ctx();
            open [fr/2]half(p)();
            end_ref_readonly(p);
            close [fr]half(x)();
        } {
            close Ctx();
            close_frac_borrow_for_init_ref_lemma::<F>();
        }
    }
    close F_share(k, t, p);
    leak F_share(k, t, p);
}
@*/

impl F {
    pub fn new() -> F {
        let r = F { v: std::ptr::null_mut() };
        //@ close F_own(_t, r);
        r
    }
}

pub unsafe trait IsF: Sized {
    unsafe fn is_f() -> bool;
    //@ req true;
    //@ ens result == (typeid(Self) == typeid(F));
}

unsafe impl IsF for F {
    unsafe fn is_f() -> bool
    //@ req true;
    //@ ens result == (typeid(F) == typeid(F));
    {
        true
    }
}

unsafe fn boom(l: *mut F)
//@ req thread_token(?t) &*& is_Freeze(typeid(F)) == true &*& *l |-> ?v &*& ref_origin(l) == l;
//@ ens false;
{
    //@ let k = begin_lifetime();
    //@ produce_type_interp::<F>();
    //@ close F_own(t, v);
    //@ close Freeze_borrow_content::<F>(t, l, 1/2)();
    //@ borrow(k, Freeze_borrow_content::<F>(t, l, 1/2));
    //@ share_full_borrow_Freeze::<F>(k, t, l, 1/2); //~should_fail
    //@ open <F>.share(k, t, l);
    //@ open_frac_borrow(k, half(l), 1/2);
    //@ open [?q]half(l)();
    //@ open thread_token(t);
    //@ open_nonatomic_borrow(k, t, MaskTop, 1/2);
    //@ open half(l)();
    //@ points_to_limits(l);
    //@ assert false;
}

unsafe fn needs_default_share()
//@ req is_plain_enum(typeid(F)) == true;
//@ ens true;
{}

// The bound does not give the stronger fact, also not when T is F.
pub fn from_the_bound<T: Freeze + IsF>(x: T) {
    unsafe {
        if T::is_f() {
            needs_default_share(); //~should_fail
        }
    }
    std::mem::forget(x);
    //@ leak <T>.own(_, _);
}

pub fn g<T: Freeze + IsF>(x: T) {
    unsafe {
        if T::is_f() {
            let layout = Layout::new::<F>();
            let m = alloc(layout);
            if m.is_null() {
                handle_alloc_error(layout);
            }
            let f = m as *mut F;
            //@ std::alloc::alloc_aligned(m);
            //@ from_u8s_::<F>(f);
            //@ open_points_to_(f);
            f.write(F { v: std::ptr::null_mut() });
            //@ close_points_to(f);
            boom(f);
            let n = std::ptr::null::<u8>();
            let _b = *n;
        }
    }
    std::mem::forget(x);
    //@ leak <T>.own(_, _);
}
