// `f(..) /*@ on_unwind { S } @*/`: ghost steps on the path where the call f unwinds (Part C of
// designs/PROPOSAL_verifast_ch21_three_limits_2026-12-16.md). S runs after the jump out of the let_lft scopes the call
// is in (their held-back lifetime tokens are back), before the cleanup blocks and the unwind postcondition. S is
// ordinary ghost code: it makes no permission, and the two paths are checked apart.
//
// Run with unwind paths checked (with -ignore_unwind_paths, S is dropped: see on_unwind_ghost_ignored.rs). The should_fail
// lines are the attack plan's cases 13, 14, 15, 17, 18, 19 and 20. Case 16 (an on_unwind that is not directly after a
// call) is in on_unwind_ghost_not_call.rs and on_unwind_ghost_not_adjacent.rs; case 18 with goto (there is no such ghost
// statement) in on_unwind_ghost_goto.rs; case 17 with a loop spec in on_unwind_ghost_loop_spec.rs.

#![allow(dead_code)]

/*@

pred Tok() = true;

pred Need() = Tok();

@*/

unsafe fn may_panic<'a>()
//@ req [?q]lifetime_token('a);
//@ ens [q]lifetime_token('a);
//@ on_unwind_ens [q]lifetime_token('a);
{
}

unsafe fn may_panic_plain()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
}

unsafe fn nop()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
}

pub struct W(u8);

impl W {
    unsafe fn get(self) -> u8
    //@ req true;
    //@ ens result == self.0;
    //@ on_unwind_ens true;
    {
        self.0
    }
}

unsafe fn mkw(x: u8) -> W
//@ req true;
//@ ens result.0 == x;
//@ on_unwind_ens false;
{
    W(x)
}

// ---- Should pass ----

// The shape of Ch21's byteset_create: a statement-scoped let_lft around the tail call, the lifetime ended after it on the
// normal path, and in on_unwind on the panic path.
unsafe fn scoped_tail()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    may_panic/*@::<'k>@*/() /*@ on_unwind { end_lifetime(k); } @*/
    //@ end_lifetime(k);
}

// The same as a statement.
unsafe fn scoped_stmt()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    may_panic/*@::<'k>@*/() /*@ on_unwind { end_lifetime(k); } @*/;
    //@ end_lifetime(k);
}

// A chunk made on the unwind path only, for the unwind postcondition.
unsafe fn unwind_post()
//@ req true;
//@ ens true;
//@ on_unwind_ens Tok();
{
    may_panic_plain() /*@ on_unwind { close Tok(); } @*/;
}

// In a chain, the on_unwind is the call's whose `)` it follows (here `get`).
unsafe fn chain() -> u8
//@ req true;
//@ ens result == 4;
//@ on_unwind_ens Tok();
{
    mkw(4).get() /*@ on_unwind { close Tok(); } @*/
}

// (A call in a loop with a loop spec, `req ..; ens ..;`, is in on_unwind_ghost_loop_spec.rs: on this tree, a loop spec in
// a loop with an unwind path is refused with or without on_unwind; the Ch8 fix 4e6401e8 is not in it.)

// A call in a loop with an invariant.
unsafe fn in_loop_inv(n: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens Tok();
{
    let mut i = 0;
    loop {
        //@ inv true;
        if i >= n { break; }
        may_panic_plain() /*@ on_unwind { close Tok(); } @*/;
        i += 1;
    }
}

// ---- Should fail (attack plan, Part C) ----

// 13a. Ghost steps cannot make a permission: Need() needs a Tok() that is not there.
unsafe fn attack13a()
//@ req true;
//@ ens true;
//@ on_unwind_ens Need();
{
    may_panic_plain() /*@ on_unwind { close Need(); } @*/; //~should_fail
}

// 13b. assume needs -allow_assume.
unsafe fn attack13b()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    may_panic_plain() /*@ on_unwind { assume(false); } @*/; //~should_fail
}

// 14. S runs: `assert false` there is refused at its line.
unsafe fn attack14()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    may_panic_plain() /*@ on_unwind { assert false; } @*/; //~should_fail
}

// 15. S ends the lifetime whose token the rest of the unwind path still needs (here the unwind postcondition).
unsafe fn attack15()
//@ req lifetime_token(?k);
//@ ens lifetime_token(k);
//@ on_unwind_ens lifetime_token(k); //~should_fail
{
    may_panic_plain() /*@ on_unwind { end_lifetime(k); } @*/;
}

// 17. In a loop (with an invariant): a false unwind postcondition is still refused.
unsafe fn attack17(n: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false; //~should_fail
{
    let mut i = 0;
    loop {
        //@ inv true;
        if i >= n { break; }
        may_panic_plain() /*@ on_unwind { close Tok(); } @*/;
        i += 1;
    }
}

// 17b. The same in an inner let_lft scope inside the loop: S runs outside the scope and the loop body.
unsafe fn attack17b(n: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false; //~should_fail
{
    let mut i = 0;
    loop {
        //@ inv true;
        if i >= n { break; }
        //@ let k = begin_lifetime();
        //@ let_lft 'k = k;
        may_panic/*@::<'k>@*/() /*@ on_unwind { end_lifetime(k); } @*/;
        //@ end_lifetime(k);
        i += 1;
    }
}

// 18a. No ghost return in on_unwind.
unsafe fn attack18a()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    may_panic_plain() /*@ on_unwind { return; } @*/; //~should_fail
}

// 18b. No recursion through the function itself in on_unwind (a non-terminating lemma is refused where it is declared).
unsafe fn attack18b()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    may_panic_plain() /*@ on_unwind { attack18b(); } @*/; //~should_fail
}

// 18c. No non-terminating ghost loop in on_unwind.
unsafe fn attack18c()
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    may_panic_plain() /*@ on_unwind { let x = 0; while true inv true; decreases 0; { x = x + 1; } } @*/; //~should_fail
}

// 18d. No ghost break in on_unwind, also when the call is in a loop: S is outside the loop body, it cannot jump back onto
// the normal path.
unsafe fn attack18d(n: u8)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
{
    let mut i = 0;
    loop {
        //@ inv true;
        if i >= n { break; }
        may_panic_plain() /*@ on_unwind { break; } @*/; //~should_fail
        i += 1;
    }
}

// 19. The normal path does not run S: if only S ends the lifetime, the normal path leaks it.
unsafe fn attack19()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    may_panic/*@::<'k>@*/() /*@ on_unwind { end_lifetime(k); } @*/
} //~should_fail

// 20. After the scope, 'k is not a type in S.
unsafe fn attack20()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    may_panic/*@::<'k>@*/() /*@ on_unwind { close Tok(); open Tok(); assert typeid(std::marker::PhantomData<&'k u8>) == typeid(std::marker::PhantomData<&'k u8>); end_lifetime(k); } @*/ //~should_fail
    //@ end_lifetime(k);
}

fn main() {}
