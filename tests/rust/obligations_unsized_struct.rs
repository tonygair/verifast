// See obligations_unsized.rs. Here the struct itself is unsized, so a pointer to it has metadata. A proof for pointers without metadata is refused.

pub struct Tail { n: u8, xs: [u8] }

/*@

pred <Tail>.own(t, v) = true;
pred <Tail>.share(k, t, l) = (l as pointer).metadata == pointer_metadata_none;

lem Tail_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Tail)
    req lifetime_inclusion(k1, k) == true &*& [_]Tail_share(k, t, l);
    ens [_]Tail_share(k1, t, l);
{
    open Tail_share(k, t, l);
    close Tail_share(k1, t, l);
    leak Tail_share(k1, t, l);
}

lem Tail_share_full(k: lifetime_t, t: thread_id_t, l: *Tail)
    req atomic_mask(MaskTop) &*& full_borrow(k, Tail_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l &*&
        (l as pointer).metadata == pointer_metadata_none; //~should_fail
    ens atomic_mask(MaskTop) &*& [_]Tail_share(k, t, l) &*& [q]lifetime_token(k);
{
    leak full_borrow(_, _);
    close Tail_share(k, t, l);
    leak Tail_share(k, t, l);
}

lem init_ref_Tail(p: *Tail)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Tail_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Tail_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // Doesn't matter here
}

@*/

fn main() {}
