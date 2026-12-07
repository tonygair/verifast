// SOUNDNESS (G258). As address_only.rs, for a generic struct. W<T> has no UnsafeCell as it is declared, but T can have one. The share of W is for T = S only, by
// typeid, and only says that the address is valid. The evidence for a reference to an S needs no memory, and as a predicate value it is the same for T, because
// the typeids are equal. So the safe fn `dangling` returned a reference to a dead local. Now W_share_memory has to be there.
#![allow(dead_code)]
use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::mem::ManuallyDrop;
pub struct S { v: UnsafeCell<u64> }
//@ pred <S>.own(t, s) = true;
pub struct W<T> { v: ManuallyDrop<T>, m: PhantomData<*mut T> } //~should_fail
/*@
pred<T> <W<T>>.own(t, w) = typeid(T) == typeid(S);
pred<T> <W<T>>.share(k, t, l) = typeid(T) == typeid(S) &*& is_valid_ref_address::<T>(&(*ref_origin(l)).v) == true;

lem points_to_valid_ref_address<T>(p: *T)
    req *p |-> ?v;
    ens *p |-> v &*& is_valid_ref_address(p) == true;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
}

lem W_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *W<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]W_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]W_share::<T>(k1, t, l);
{
    open W_share::<T>(k, t, l);
    close W_share::<T>(k1, t, l);
    leak W_share::<T>(k1, t, l);
}

lem W_share_full<T>(k: lifetime_t, t: thread_id_t, l: *W<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, W_full_borrow_content::<T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]W_share::<T>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_m(q, k, W_full_borrow_content::<T>(t, l));
    open W_full_borrow_content::<T>(t, l)();
    open_points_to(l);
    points_to_valid_ref_address(&(*l).v);
    close_points_to(l);
    open W_own::<T>(t, ?w);
    close W_own::<T>(t, w);
    close W_full_borrow_content::<T>(t, l)();
    close_full_borrow_m(W_full_borrow_content::<T>(t, l));
    leak full_borrow(_, _);
    close W_share::<T>(k, t, l);
    leak W_share::<T>(k, t, l);
}

lem evidence<T>(p: *W<T>)
    req typeid(T) == typeid(S) &*& is_valid_ref_address::<T>(&(*ref_origin(p)).v) == true;
    ens ref_initialized::<W<T>>(p);
{
    ref_origin_min_addr((p as pointer).provenance);
    ref_origin_max_addr((p as pointer).provenance);
    let s = &(*p).v as *S;
    close_ref_initialized_S(s, 1);
    close ref_initialized_::<S>(s)();
    open ref_initialized_::<T>(&(*p).v)();
    close_ref_initialized_W::<T>(p, 1);
}

lem init_ref_W<T>(p: *W<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]W_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]W_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<W<T>>(p));
{
    open W_share::<T>(k, t, x);
    ref_init_perm_inv();
    leak ref_init_perm(_, _);
    evidence::<T>(p);
    close W_share::<T>(k, t, p);
    leak W_share::<T>(k, t, p);
    close ref_initialized_::<W<T>>(p)();
    borrow_m(k, ref_initialized_(p));
    full_borrow_into_frac_m(k, ref_initialized_(p));
    leak borrow_end_token(_, _);
}
@*/

unsafe fn rd<U: Copy, T: Copy>(q: *mut U) -> T
//@ req *(q as *T) |-> ?v;
//@ ens *(q as *T) |-> v &*& result == v;
//@ on_unwind_ens false;
{
    *(q as *mut T)
}

unsafe fn early<'a>() -> &'a W<S>
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<W<S>>.share)('a, t, result) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& [_]ref_initialized(result);
//@ on_unwind_ens false;
{
    let p: &'a W<S>;
    {
        let mut s = W { v: ManuallyDrop::new(S { v: UnsafeCell::new(7) }), m: PhantomData };
        //@ points_to_valid_ref_address(&s.v);
        //@ let r = precreate_ref(&s);
        //@ ref_init_perm_inv();
        //@ ref_origin_min_addr((&s as pointer).provenance);
        //@ ref_origin_max_addr((&s as pointer).provenance);
        //@ evidence::<S>(r);
        //@ leak ref_init_perm(_, _);
        let mut k = &s;
        p = rd(&raw mut k);
    }
    //@ close ref_initialized_::<W<S>>(r)();
    //@ borrow('a, ref_initialized_(r));
    //@ leak borrow_end_token('a, ref_initialized_(r));
    //@ full_borrow_into_frac('a, ref_initialized_(r));
    //@ close <W<S>>.share('a, t, r);
    //@ leak <W<S>>.share('a, t, r);
    //@ evidence::<S>(r);
    //@ leak ref_initialized(r);
    p
}

pub fn dangling<'a>() -> &'a W<S> {
    unsafe { early/*@::<'a>@*/() }
}

fn main() {
    //@ produce_lifetime_token_static();
    let _r = dangling();
}
