// Ch28 C1, must fail (as copy_dup_struct_own.rs, with an attempted proof): a Copy struct whose user-defined own is not duplicable (it holds a unique token), with a user share.
// own_Copy_dup would duplicate the token for a caller with T = Tok; VeriFast instead demands the proof obligation Tok_copy (copy out
// of a share gives own, as often as one likes), which cannot be proved for this own. Refused: Tok_copy has no proof.
#![allow(dead_code)]

pub struct Tok { n: u32 }
impl Copy for Tok {}
impl Clone for Tok {
    fn clone(&self) -> Tok {
        loop {
            //@ inv thread_token(_t);
        }
    }
}

/*@

pred token(n: u32;);

pred <Tok>.own(t, v) = token(v.n);

pred <Tok>.share(k, t, l) = [_]exists::<Tok>(?v) &*& [_]frac_borrow(k, mk_points_to(l, v));

lem Tok_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Tok)
    req lifetime_inclusion(k1, k) == true &*& [_]Tok_share(k, t, l);
    ens [_]Tok_share(k1, t, l);
{
    open Tok_share(k, t, l);
    assert [_]exists::<Tok>(?v);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    close Tok_share(k1, t, l);
    leak Tok_share(k1, t, l);
}

lem Tok_share_full(k: lifetime_t, t: thread_id_t, l: *Tok)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Tok_full_borrow_content(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Tok_share(k, t, l);
{
    assume(false);
}

lem init_ref_Tok(p: *Tok)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Tok_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Tok_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}

// An attempt to prove Tok_copy: it fails, because the share holds no token.
lem Tok_copy(k: lifetime_t, t: thread_id_t, l: *Tok)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& [_]Tok_share(k, t, l);
    ens [q]lifetime_token(k) &*& exists::<Tok>(?v) &*& [_]frac_borrow(k, mk_points_to::<Tok>(l, v)) &*& Tok_own(t, v);
{
    open Tok_share(k, t, l);
    assert [_]exists::<Tok>(?v);
    close exists::<Tok>(v);
    close Tok_own(t, v); // Refused here: no token(v.n).
}

@*/

fn twice<T: Copy>(v: T)
//@ req thread_token(?t) &*& t == currentThread &*& <T>.own(t, v);
//@ ens thread_token(t) &*& <T>.own(t, v) &*& <T>.own(t, v);
{
    //@ own_Copy_dup::<T>(t, v);
}

fn main() {}
