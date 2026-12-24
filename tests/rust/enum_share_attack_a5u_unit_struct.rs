// ATTACK a5u (unit struct form; must fail): the same gap as a1, with a run-time consequence. P is a private struct without fields, so the
// translator calls it "plain" (all of its zero fields are public), yet the program may define <P>.own, and does: own of a P is
// the permission for the byte at gp(), holding 0. E::A(P) is then "plain-shared", and E_share keeps [_] of that own for good,
// past the end of the lifetime. So after the owner gets everything back and writes 1, VeriFast still lets one read 0.
// `boom` returns 1 when run, yet VeriFast proves `result == 0`.
struct P;
pub enum E { A(P) }

/*@
fix gp() -> *u8;
pred <P>.own(t, v) = *gp() |-> 0;
@*/

unsafe fn rd(g: *mut u8) -> u8
//@ req [?f](*g |-> ?v);
//@ ens [f](*g |-> v) &*& result == v;
{
    *g
}

unsafe fn sink(g: *mut u8)
//@ req *g |-> _;
//@ ens true;
{
    //@ leak *g |-> _;
}

unsafe fn boom(l: *mut E, g: *mut u8) -> u8
//@ req *l |-> ?v &*& <E>.own(?t, v) &*& g == gp();
//@ ens result == 0;
{
    //@ let k = begin_lifetime();
    //@ produce_type_interp::<E>();
    //@ close_full_borrow_content::<E>(t, l);
    //@ borrow(k, <E>.full_borrow_content(t, l));
    //@ share_full_borrow::<E>(k, t, l);
    //@ open E_share(k, t, l);
    //@ assert [_]exists::<E>(?w);
    //@ match w { E::A(p) => { open [?f1]E_own(t, w); open [f1]P_own(t, p); } }
    //@ end_lifetime(k);
    //@ borrow_end(k, <E>.full_borrow_content(t, l));
    //@ open_full_borrow_content::<E>(t, l);
    //@ assert *l |-> ?v2;
    //@ match v2 { E::A(p2) => { open E_own(t, v2); open P_own(t, p2); } }
    //@ leak type_interp::<E>();
    //@ leak *l |-> _;
    *g = 1;
    sink(g);
    rd(g)
}

fn main() {}
