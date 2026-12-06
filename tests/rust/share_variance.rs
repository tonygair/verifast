// No S5 here. C is covariant in 'a (rustc), and so is its `.own`; its `.share` is not, because `mark` writes shared state whose
// meaning depends on 'a. Flags: -skip_specless_fns -ignore_unwind_paths
use std::marker::PhantomData;

pub struct C<'a, 'c> {
    p: *mut u8,
    a: PhantomData<&'a u8>,
    c: PhantomData<*mut &'c u8>,
}

/*@

fix flag_ok(b: u8, a: lifetime_t, c: lifetime_t) -> bool { b == 0 || lifetime_inclusion(a, c) }

pred_ctor flag<'a, 'c>(p: *u8)() = *p |-> ?b &*& flag_ok(b, 'a, 'c) == true;

pred<'a, 'c> <C<'a, 'c>>.own(t, v) = flag::<'a, 'c>(v.p)();

lem C_own_mono<'a0, 'a1, 'c>()
    req C_own::<'a0, 'c>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens C_own::<'a1, 'c>(t, C::<'a1, 'c> { p: v.p as *_ });
{
    open C_own::<'a0, 'c>(t, v);
    open flag::<'a0, 'c>(v.p)();
    assert *v.p |-> ?b;
    if b != 0 { lifetime_inclusion_trans('a1, 'a0, 'c); }
    close flag::<'a1, 'c>(v.p)();
    close C_own::<'a1, 'c>(t, C::<'a1, 'c> { p: v.p as *_ });
}

pred<'a, 'c> <C<'a, 'c>>.share(k, t, l) =
    [_]exists::<C<'a, 'c>>(?v) &*& [_]frac_borrow(k, mk_points_to(l, v));

lem C_share_mono<'a, 'c>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *C<'a, 'c>)
    req lifetime_inclusion(k1, k) == true &*& [_]C_share::<'a, 'c>(k, t, l);
    ens [_]C_share::<'a, 'c>(k1, t, l);
{
    open C_share::<'a, 'c>(k, t, l);
    assert [_]exists::<C<'a, 'c>>(?v);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    close C_share::<'a, 'c>(k1, t, l);
    leak C_share::<'a, 'c>(k1, t, l);
}

lem C_share_full<'a, 'c>(k: lifetime_t, t: thread_id_t, l: *C<'a, 'c>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, C_full_borrow_content::<'a, 'c>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]C_share::<'a, 'c>(k, t, l);
{
    open_full_borrow_strong_m_(k, C_full_borrow_content::<'a, 'c>(t, l));
    open C_full_borrow_content::<'a, 'c>(t, l)();
    assert *l |-> ?v;
    open C_own::<'a, 'c>(t, v);
    close mk_points_to::<C<'a, 'c>>(l, v)();
    close sep(mk_points_to(l, v), flag::<'a, 'c>(v.p))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(mk_points_to(l, v), flag::<'a, 'c>(v.p)), C_full_borrow_content::<'a, 'c>(t, l))() {
        open sep(mk_points_to(l, v), flag::<'a, 'c>(v.p))();
        open mk_points_to::<C<'a, 'c>>(l, v)();
        close C_own::<'a, 'c>(t, v);
        open_points_to(l);
        close C_full_borrow_content::<'a, 'c>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, mk_points_to(l, v), flag::<'a, 'c>(v.p));
    full_borrow_into_frac_m(k, mk_points_to(l, v));
    leak full_borrow(k, flag::<'a, 'c>(v.p));
    close exists::<C<'a, 'c>>(v);
    leak exists::<C<'a, 'c>>(v);
    close C_share::<'a, 'c>(k, t, l);
    leak C_share::<'a, 'c>(k, t, l);
}


// The attempt to prove the new obligation. The fields are fine; the flag's borrow is not.
lem C_share_upcast<'a0, 'a1, 'c>(k: lifetime_t, t: thread_id_t, l: *C<'a0, 'c>)
    req [_]C_share::<'a0, 'c>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<C<'a0, 'c>, C<'a1, 'c>>() == true;
    ens [_]C_share::<'a1, 'c>(k, t, l as *C<'a1, 'c>);
{
    open C_share::<'a0, 'c>(k, t, l);
    assert [_]exists::<C<'a0, 'c>>(?v);
    let l1 = l as *C<'a1, 'c>;
    let v1 = upcast::<C<'a0, 'c>, C<'a1, 'c>>(v);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<C<'a0, 'c>>(l, v)();
        points_to_upcast::<C<'a0, 'c>, C<'a1, 'c>>(l);
        close [f]mk_points_to::<C<'a1, 'c>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<C<'a1, 'c>>(l1, v1)();
            points_to_downcast::<C<'a0, 'c>, C<'a1, 'c>>(l, v);
            close [f]mk_points_to::<C<'a0, 'c>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    C_upcast::<'a0, 'a1, 'c>(v);
    close exists::<C<'a1, 'c>>(v1);
    leak exists::<C<'a1, 'c>>(v1);
    close C_share::<'a1, 'c>(k, t, l1);
    leak C_share::<'a1, 'c>(k, t, l1);
}

lem init_ref_C<'a, 'c>(p: *C<'a, 'c>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]C_share::<'a, 'c>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]C_share::<'a, 'c>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open C_share::<'a, 'c>(k, t, x);
    assert [_]exists::<C<'a, 'c>>(?v);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, v), q);
    open [?fr]mk_points_to::<C<'a, 'c>>(x, v)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<C<'a, 'c>>(p, v)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> v);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<C<'a, 'c>>(Ctx, fr, mk_points_to(p, v), p, mk_points_to(x, v))() {
            open Ctx();
            open [fr/2]mk_points_to::<C<'a, 'c>>(p, v)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<C<'a, 'c>>(x, v)();
        } {
            close_frac_borrow_for_init_ref_lemma::<C<'a, 'c>>();
        }
    }
    close C_share::<'a, 'c>(k, t, p);
    leak C_share::<'a, 'c>(k, t, p);
}

@*/

