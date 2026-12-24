// ATTACK a3 (nested in an all-public struct) (must fail): a private struct without fields counts as "plain" (all its fields are public, vacuously), but the
// program may define its own (it has no public fields). Its own then need not be pure, and E_share hands out [_] of it for good.
struct P {}
struct Q { pub p: P }
pub enum E { A(Q) }

/*@
fix gp() -> *u8;
pred <P>.own(t, v) = *gp() |-> ?_;
@*/

unsafe fn boom(l: *mut E)
//@ req thread_token(?t) &*& *l |-> ?v &*& <E>.own(t, v);
//@ ens false;
{
    //@ let k = begin_lifetime();
    //@ produce_type_interp::<E>();
    //@ close_full_borrow_content::<E>(t, l);
    //@ borrow(k, <E>.full_borrow_content(t, l));
    //@ share_full_borrow::<E>(k, t, l);
    //@ open E_share(k, t, l);
    //@ assert [_]exists::<E>(?w);
    //@ match w { E::A(q) => { open [?f1]E_own(t, w); open [f1]Q_own(t, q); open [f1]P_own(t, q.p); } }
    //@ end_lifetime(k);
    //@ borrow_end(k, <E>.full_borrow_content(t, l));
    //@ open_full_borrow_content::<E>(t, l);
    //@ assert *l |-> ?v2;
    //@ match v2 { E::A(q2) => { open E_own(t, v2); open Q_own(t, q2); open P_own(t, q2.p); } }
    //@ points_to_limits(gp());
    //@ leak type_interp::<E>();
}

fn main() {}
