// SOUNDNESS (G273). As ctor_pat_own.rs, for <S>.share and S_sync. (The assumes are in obligations that `all_threads_are_one` does not use.)
pub struct S { x: u8 } //~should_fail
/*@
inductive tn = tn(thread_id_t, i32);
pred hid(x: tn) = match x { tn(t, n) => t == default_tid() };
pred <S>.own(t, s) = true;
pred <S>.share(k, t, l) = hid(tn(t, _));
lem S_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *S)
    req lifetime_inclusion(k1, k) == true &*& [_]S_share(k, t, l);
    ens [_]S_share(k1, t, l);
{ open [?f]S_share(k, t, l); close [f]S_share(k1, t, l); leak [f]S_share(k1, t, l); }
lem S_share_full(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& full_borrow(k, S_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]S_share(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }
lem init_ref_S(p: *S)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]S_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]S_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{ assume(false); }
lem all_threads_are_one(k: lifetime_t, t1: thread_id_t, l: *S)
    nonghost_callers_only
    req true;
    ens t1 == default_tid();
{
    close hid(tn(default_tid(), 0));
    close S_share(k, default_tid(), l);
    leak S_share(k, default_tid(), l);
    produce_type_interp::<S>();
    Sync::sync::<S>(k, default_tid(), t1, l);
    open S_share(k, t1, l);
    open hid(_);
    leak type_interp::<S>();
}
@*/
fn main() {}
