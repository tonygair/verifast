// SOUNDNESS (G258). Knot contains itself, through an associated type. So Knot_share_memory cannot be about the share of a field: that can be the share that the
// lemma is for. Here the share of the field is assumed. The other lemmas are assumed too.
#![allow(dead_code)]
trait Tr { type A; }
impl Tr for u8 { type A = Knot; }
struct Knot { x: <u8 as Tr>::A, y: <u8 as Tr>::A, v: std::cell::UnsafeCell<u8>, m: std::marker::PhantomData<*mut u8> } //~should_fail
/*@
pred <Knot>.own(t, s) = true;
pred <Knot>.share(k, t, l) = true;

lem Knot_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Knot)
    req lifetime_inclusion(k1, k) == true &*& [_]Knot_share(k, t, l);
    ens [_]Knot_share(k1, t, l);
{ assume(false); }

lem Knot_share_full(k: lifetime_t, t: thread_id_t, l: *Knot)
    req atomic_mask(MaskTop) &*& full_borrow(k, Knot_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]Knot_share(k, t, l) &*& [q]lifetime_token(k);
{ assume(false); }

lem init_ref_Knot(p: *Knot)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Knot_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Knot_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{ assume(false); }

lem Knot_share_memory(k: lifetime_t, t: thread_id_t, l: *Knot)
    req atomic_mask(MaskTop) &*& thread_token(t) &*& [?q]lifetime_token(k) &*& [_]Knot_share(k, t, l);
    ens exists::<i32>(?i) &*& i == 4 &*& field_is_shared(k, t, &(*ref_origin(l)).x);
{ assume(false); }
@*/
fn main() {}
