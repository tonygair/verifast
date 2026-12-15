// T4, Approved 2026-12-15. The G392 fact for `returning(r)` is given only to the outcome of a call made by real code, in the run with unwind
// paths checked. A fn_outcome value that is not a call outcome, e.g. read from memory in a contract or when a predicate is opened, gets
// nothing, in either run. (Cases C15 and C16 of the independent attack, CH28_t3t4attack_2026-12-15.) Run both ways.

// C15: the value of a points-to at type fn_outcome<*u8> in a real function's precondition.
unsafe fn from_points_to(p: *mut u8)
//@ req *(p as *fn_outcome<*u8>) |-> ?o;
//@ ens *(p as *fn_outcome<*u8>) |-> o &*& o == unwinding || (fn_outcome_result(o) as pointer).metadata == pointer_metadata_none; //~should_fail
//@ on_unwind_ens true;
{
}

// C16: the same values produced when a predicate is opened; with the fact, two lengths would give false.
/*@
pred P(p: *fn_outcome<*u8>, n: usize) = *p |-> ?o &*& o != unwinding &*& (fn_outcome_result(o) as pointer).metadata == pointer_metadata_of_len(n);
@*/

unsafe fn from_predicate(p: *mut u8, q: *mut u8)
//@ req P(p as *fn_outcome<*u8>, 3) &*& P(q as *fn_outcome<*u8>, 4);
//@ ens false; //~should_fail
//@ on_unwind_ens true;
{
    //@ open P(p as *fn_outcome<*u8>, 3);
    //@ open P(q as *fn_outcome<*u8>, 4);
    //@ assert pointer_metadata_as_usize(pointer_metadata_of_len(3)) == 3;
    //@ assert pointer_metadata_as_usize(pointer_metadata_of_len(4)) == 4;
}

fn main() {}
