// T3, Approved 2026-12-15. One safety proof text for both runs. Without -ignore_unwind_paths, `call()` yields a fn_outcome<R>, which the proof
// matches. With -ignore_unwind_paths, no call unwinds, and `let o = call(); match o { returning(x) => { S1 } unwinding => { S2 } } S3` is checked as
// `let x = call(); { S1 } S3`. Run both ways. See safety_proof_outcome_match_refused.rs and safety_proof_outcome_match_run2.rs for what is refused.

pub struct Pos { v: i32 }

//@ pred <Pos>.own(t, p) = p.v > 0;

pub fn make(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
//@ safety_proof { let o = call(); match o { returning(r) => { close <Pos>.own(_t, r); } unwinding => { } } }
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// Statements before the call, in both arms, and after the match.
pub fn make_more(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == n &*& n > 0;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    assert true;
    let o = call();
    match o {
        returning(r) => {
            assert r.v > 0;
            close <Pos>.own(_t, r);
        }
        unwinding => {
            assert true;
        }
    }
    assert true;
}
@*/
{
    if n <= 0 { panic!("not positive"); }
    Pos { v: n }
}

// The plain forms still work in both runs where they did before.
pub fn make_plain(n: i32) -> i32
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
//@ safety_proof { call(); }
{
    if n < 0 { panic!("negative"); }
    n
}

fn main() {}
