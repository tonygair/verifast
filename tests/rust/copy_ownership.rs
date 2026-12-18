// Safe code can copy a value of a Copy type out of a shared reference. So share must give own for the value, as often as one likes (G274, G280).
#![allow(dead_code)]

// The program defines neither own nor share: both are false, because P is Copy.
pub struct P { x: i32 }
impl Copy for P {}
impl Clone for P {
    fn clone(&self) -> P {
        loop {
            //@ inv thread_token(_t);
        }
    }
}

/*@
lem no_share(k: lifetime_t, t: thread_id_t, l: *P)
    req true;
    ens [_]P_share(k, t, l);
{
    close P_share(k, t, l); //~should_fail
    leak P_share(k, t, l);
}
@*/

// P1 is not Copy: share is not false, and nobody can get a P1 out of the reference. (For P, see copy_promoted.rs.) The constant's
// `<&'static P1>.own` (produce_const_ref) is the folded `Shared_ref_own`, and the generated postcondition wants its body
// `[_]P1_share('static, t, r)`; VeriFast opens it automatically, as `open Shared_ref_own::<'static, P1>()(_t, r);` would.
pub struct P1 { x: i32 }

pub fn get1() -> &'static P1 {
    let r: &'static P1 = &P1 { x: 0 };
    //@ leak <&'static P1>.own(_, _);
    r
}

// With public fields, own and share are those of the fields.
pub struct Q { pub x: i32 }
impl Copy for Q {}
impl Clone for Q {
    fn clone(&self) -> Q {
        loop {
            //@ inv thread_token(_t);
        }
    }
}

pub fn make_q() -> Q {
    let q = Q { x: 1 };
    //@ close Q_own(_t, q);
    q
}

// An honest Copy type with its own predicates.
pub struct Even { n: u32 }

/*@

pred <Even>.own(t, v) = v.n % 2 == 0;

pred <Even>.share(k, t, l) = [_]exists::<Even>(?v) &*& [_]frac_borrow(k, mk_points_to(l, v)) &*& v.n % 2 == 0;

lem Even_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Even)
    req lifetime_inclusion(k1, k) == true &*& [_]Even_share(k, t, l);
    ens [_]Even_share(k1, t, l);
{
    open Even_share(k, t, l);
    assert [_]exists::<Even>(?v);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    close Even_share(k1, t, l);
    leak Even_share(k1, t, l);
}

lem Even_share_full(k: lifetime_t, t: thread_id_t, l: *Even)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Even_full_borrow_content(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Even_share(k, t, l);
{
    open_full_borrow_strong_m_(k, Even_full_borrow_content(t, l));
    open Even_full_borrow_content(t, l)();
    assert *l |-> ?v;
    open Even_own(t, v);
    close mk_points_to::<Even>(l, v)();
    produce_lem_ptr_chunk restore_full_borrow_(True, mk_points_to(l, v), Even_full_borrow_content(t, l))() {
        open mk_points_to::<Even>(l, v)();
        close Even_own(t, v);
        open_points_to(l);
        close Even_full_borrow_content(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_into_frac_m(k, mk_points_to(l, v));
    close exists::<Even>(v);
    leak exists::<Even>(v);
    close Even_share(k, t, l);
    leak Even_share(k, t, l);
}

lem init_ref_Even(p: *Even)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Even_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Even_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Even_share(k, t, x);
    assert [_]exists::<Even>(?v);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, v), q);
    open [?fr]mk_points_to::<Even>(x, v)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<Even>(p, v)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> v);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<Even>(Ctx, fr, mk_points_to(p, v), p, mk_points_to(x, v))() {
            open Ctx();
            open [fr/2]mk_points_to::<Even>(p, v)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<Even>(x, v)();
        } {
            close_frac_borrow_for_init_ref_lemma::<Even>();
        }
    }
    close Even_share(k, t, p);
    leak Even_share(k, t, p);
}

lem Even_copy(k: lifetime_t, t: thread_id_t, l: *Even)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& [_]Even_share(k, t, l);
    ens [q]lifetime_token(k) &*& exists::<Even>(?v) &*& [_]frac_borrow(k, mk_points_to::<Even>(l, v)) &*& Even_own(t, v);
{
    open Even_share(k, t, l);
    assert [_]exists::<Even>(?v);
    close Even_own(t, v);
    close exists::<Even>(v);
}

@*/

impl Copy for Even {}
impl Clone for Even {
    fn clone(&self) -> Even {
        loop {
            //@ inv thread_token(_t);
        }
    }
}

// Here share does not say that the number is even.
pub struct Odd { n: u32 }

/*@

pred <Odd>.own(t, v) = v.n % 2 == 1;

pred <Odd>.share(k, t, l) = true;

lem Odd_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Odd)
    req lifetime_inclusion(k1, k) == true &*& [_]Odd_share(k, t, l);
    ens [_]Odd_share(k1, t, l);
{
    close Odd_share(k1, t, l);
    leak Odd_share(k1, t, l);
}

lem Odd_share_full(k: lifetime_t, t: thread_id_t, l: *Odd)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, Odd_full_borrow_content(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]Odd_share(k, t, l);
{
    leak full_borrow(_, _);
    close Odd_share(k, t, l);
    leak Odd_share(k, t, l);
}

lem init_ref_Odd(p: *Odd)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Odd_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Odd_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}

lem Odd_copy(k: lifetime_t, t: thread_id_t, l: *Odd)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& [_]Odd_share(k, t, l);
    ens [q]lifetime_token(k) &*& exists::<Odd>(?v) &*& [_]frac_borrow(k, mk_points_to::<Odd>(l, v)) &*& Odd_own(t, v); //~should_fail
{
    open Odd_share(k, t, l);
    close exists::<Odd>(Odd { n: 1 });
    close Odd_own(t, Odd { n: 1 });
}

@*/

impl Copy for Odd {}
impl Clone for Odd {
    fn clone(&self) -> Odd {
        loop {
            //@ inv thread_token(_t);
        }
    }
}

fn main() {}
