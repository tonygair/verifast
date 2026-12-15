// T3 and T4, Approved 2026-12-15. Without -ignore_unwind_paths, the unwinding arm of a safety proof's match is checked, and the outcome may be
// `unwinding`: a false claim there is refused. The G392 fact of T4 is about the value that `returning` carries, not about fn_outcome_result of
// an unwinding outcome. Run without -ignore_unwind_paths.

pub struct Pos { v: i32 }

//@ pred <Pos>.own(t, p) = p.v > 0;

// A false claim in the unwinding arm.
pub fn false_in_unwinding_arm(n: i32) -> Pos
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result.v == 1;
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => { close <Pos>.own(_t, r); }
        unwinding => { assert false; } //~should_fail
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    Pos { v: 1 }
}

// The result is not in scope after the match.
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

pub fn thin(n: i32) -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    let o = call();
    match o {
        returning(r) => {
            assert (r as pointer).metadata == pointer_metadata_none;
            assert (fn_outcome_result(o) as pointer).metadata == pointer_metadata_none;
        }
        unwinding => {
            assert (fn_outcome_result(o) as pointer).metadata == pointer_metadata_none; //~should_fail
        }
    }
}
@*/
{
    if n < 0 { panic!("negative"); }
    std::ptr::null()
}

fn main() {}
