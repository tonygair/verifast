// ATTACK a1: generic `<[T]>::fill` (TRUSTED) asks for no token of the lifetimes inside T, but std's fill runs T's clone_from
// (so T::clone) for a non-Copy T. VeriFast's contract for `<W<'k> as Clone>::clone` gives the body a part of 'k's token
// (probe a1b). W<'k>'s ownership says 'k is dead (an honest type: its lemmas are proven, no assume). If VeriFast accepts
// `dead_fill`, std's fill runs a verified function whose precondition (a live 'k) is false: clone derives `false` below.
#![allow(dead_code)]
use std::marker::PhantomData;

pub struct W<'k> {
    x: u8,
    m: PhantomData<*mut &'k u8>,
}

/*@

pred<'k> <W<'k>>.own(t, v) = [_]lifetime_dead_token('k);

pred<'k> <W<'k>>.share(k, t, l) = [_]exists::<W<'k>>(?v) &*& [_]frac_borrow(k, mk_points_to(l, v)) &*& [_]lifetime_dead_token('k);

pred False() = false;

lem W_share_mono<'k>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *W<'k>)
    req lifetime_inclusion(k1, k) == true &*& [_]W_share::<'k>(k, t, l);
    ens [_]W_share::<'k>(k1, t, l);
{
    open W_share::<'k>(k, t, l);
    assert [_]exists::<W<'k>>(?v);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    close W_share::<'k>(k1, t, l);
    leak W_share::<'k>(k1, t, l);
}

lem W_share_full<'k>(k: lifetime_t, t: thread_id_t, l: *W<'k>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, W_full_borrow_content::<'k>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]W_share::<'k>(k, t, l);
{
    open_full_borrow_strong_m_(k, W_full_borrow_content::<'k>(t, l));
    open W_full_borrow_content::<'k>(t, l)();
    assert *l |-> ?v;
    open W_own::<'k>(t, v);
    assert [_]lifetime_dead_token('k);
    close mk_points_to::<W<'k>>(l, v)();
    {
    pred Ctx() = [_]lifetime_dead_token('k);
    produce_lem_ptr_chunk restore_full_borrow_(Ctx, mk_points_to(l, v), W_full_borrow_content::<'k>(t, l))() {
        open Ctx();
        open mk_points_to::<W<'k>>(l, v)();
        close W_own::<'k>(t, v);
        open_points_to(l);
        close W_full_borrow_content::<'k>(t, l)();
    } {
        close Ctx();
        close_full_borrow_strong_m_();
    }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, v));
    close exists::<W<'k>>(v);
    leak exists::<W<'k>>(v);
    close W_share::<'k>(k, t, l);
    leak W_share::<'k>(k, t, l);
}

lem init_ref_W<'k>(p: *W<'k>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]W_share::<'k>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]W_share::<'k>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open W_share::<'k>(k, t, x);
    assert [_]exists::<W<'k>>(?v);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, v), q);
    open [?fr]mk_points_to::<W<'k>>(x, v)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<W<'k>>(p, v)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> v);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<W<'k>>(Ctx, fr, mk_points_to(p, v), p, mk_points_to(x, v))() {
            open Ctx();
            open [fr/2]mk_points_to::<W<'k>>(p, v)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<W<'k>>(x, v)();
        } {
            close_frac_borrow_for_init_ref_lemma::<W<'k>>();
        }
    }
    close W_share::<'k>(k, t, p);
    leak W_share::<'k>(k, t, p);
}

@*/

impl<'k> Clone for W<'k> {
    fn clone(&self) -> W<'k> {
        //@ assert [?q]lifetime_token('k);
        //@ open W_share::<'k>(_, _, _);
        //@ full_borrow_fake('k, False);
        //@ open_full_borrow(q, 'k, False);
        //@ open False();
        // From here on anything verifies: a write through a dangling pointer (no memory there).
        unsafe { *std::ptr::dangling_mut::<u8>() = 1; }
        W { x: 0, m: PhantomData }
    }
}

// The caller: 'k is dead, and it has W<'k>s (owned: a dead token is all their ownership asks).
unsafe fn dead_fill<'k>(s: &mut [W<'k>], v: W<'k>)
//@ req thread_token(?t) &*& lifetime_token('k) &*& (s as *W<'k>)[..s.len()] |-> ?vs &*& foreach(vs, own::<W<'k>>(t)) &*& <W<'k>>.own(t, v);
//@ ens thread_token(t) &*& (s as *W<'k>)[..s.len()] |-> ?ws &*& foreach(ws, own::<W<'k>>(t));
//@ on_unwind_ens thread_token(t) &*& (s as *W<'k>)[..s.len()] |-> ?ws &*& foreach(ws, own::<W<'k>>(t));
{
    //@ end_lifetime('k);
    s.fill(v); //~should_fail
}

// Control: the same call of clone made directly is refused (its contract asks for a part of 'k's token).
unsafe fn dead_clone<'k>(v: &W<'k>) -> W<'k>
//@ req thread_token(?t) &*& lifetime_token('k) &*& [_](<W<'k>>.share('k, t, v));
//@ ens thread_token(t) &*& <W<'k>>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ end_lifetime('k);
    v.clone() //~should_fail
}

fn main() {}
