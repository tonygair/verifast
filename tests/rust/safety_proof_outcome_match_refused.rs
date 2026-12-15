// T3, Approved 2026-12-15. With -ignore_unwind_paths, only the exact shape `let o = call(); match o { returning(x) => { S1 } unwinding => { S2 } } S3`
// is accepted, checked as `let x = call(); { S1 } S3`. The unwinding arm is dead and gives nothing; `o` is not bound; x and S1's variables are not
// in scope after the match; other shapes are refused as before. Run with -ignore_unwind_paths.

pub struct Pos { v: i32 }

//@ pred <Pos>.own(t, p) = p.v > 0;

// The own closed in the unwinding arm does not count.
pub fn unwinding_arm_closes(n: i32) -> Pos //~should_fail
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => { }
        unwinding => { close <Pos>.own(_t, Pos { v: 1 }); }
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// x is not in scope after the match.
pub fn result_after_match(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => { }
        unwinding => { }
    }
    close <Pos>.own(_t, r); //~should_fail
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// Nor is a variable that S1 declares.
pub fn s1_local_after_match(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => { let r2 = r; }
        unwinding => { }
    }
    close <Pos>.own(_t, r2); //~should_fail
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// The outcome is not bound: not in the arm.
pub fn outcome_in_arm(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => { assert o == returning(r); close <Pos>.own(_t, r); } //~should_fail
        unwinding => { }
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// Nor after the match.
pub fn outcome_after_match(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => { close <Pos>.own(_t, r); }
        unwinding => { }
    }
    assert o == o; //~should_fail
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// The arms in the other order: refused as before.
pub fn arms_swapped(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o { //~should_fail
        unwinding => { }
        returning(r) => { close <Pos>.own(_t, r); }
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// A statement between the call and the match: refused as before.
pub fn statement_between(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    assert true;
    match o { //~should_fail
        returning(r) => { close <Pos>.own(_t, r); }
        unwinding => { }
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// A match on something else than the outcome is an ordinary match, checked as before (accepted: p is returning(0), so its unwinding arm is
// infeasible, and o is the result).
pub fn match_other(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let p = returning(0);
    let o = call();
    match p {
        returning(r) => { close <Pos>.own(_t, o); }
        unwinding => { assert false; }
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// The returning arm still has to do the work: a false claim there is refused.
pub fn false_in_returning_arm(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => { assert r.v == 2; close <Pos>.own(_t, r); } //~should_fail
        unwinding => { }
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

fn main() {}
