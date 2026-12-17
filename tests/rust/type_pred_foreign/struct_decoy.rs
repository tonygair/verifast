// SOUNDNESS (G262). The proof obligations for a struct S are about the predicate S_share. So <S>.share must be that one. Here, they are proved for a harmless
// S_share, while <S>.share is false. (The assume is in an obligation that `boom` does not use.)
pub struct S { x: u8 }
/*@
pred G(k: lifetime_t, t: thread_id_t, l: *S) = false;
type_pred_def <S>.share = G; //~should_fail
pred S_share(k: lifetime_t, t: thread_id_t, l: *S) = true;

lem S_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *S)
    req lifetime_inclusion(k1, k) == true &*& [_]S_share(k, t, l);
    ens [_]S_share(k1, t, l);
{ close S_share(k1, t, l); leak S_share(k1, t, l); }

lem S_share_full(k: lifetime_t, t: thread_id_t, l: *S)
    req atomic_mask(MaskTop) &*& full_borrow(k, S_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]S_share(k, t, l) &*& [q]lifetime_token(k);
{ leak full_borrow(_, _); close S_share(k, t, l); leak S_share(k, t, l); }

lem init_ref_S(p: *S)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]S_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]S_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{ assume(false); }

lem S_sync(t1: thread_id_t)
    req [_]S_share(?k, ?t0, ?l);
    ens [_]S_share(k, t1, l);
{ close S_share(k, t1, l); leak S_share(k, t1, l); }

lem boom(k: lifetime_t, t: thread_id_t, l: *S)
    nonghost_callers_only
    req full_borrow(k, <S>.full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens false;
{
    produce_type_interp::<S>();
    share_full_borrow::<S>(k, t, l);
    open G(k, t, l);
}
@*/
fn main() {}
