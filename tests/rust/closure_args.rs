// Passing closures to functions. A closure that captures nothing and is not inside a generic item is
// verified like a safe function: its body is checked against the contract generated for its signature
// (environment reference plus arguments). It is then a well-typed value of its type and may be passed to a
// function whose contract (here `<std::slice::Iter as Iterator>::fold`'s) requires only its ownership.
// Other closures are not verified, and calls that pass them are still rejected.
//
// SOUNDNESS: a closure whose arguments or output mention a lifetime gets, in its generated contract, a token for
// that lifetime that no caller provides: neither `fold` nor `FnMut::call_mut` asks for the lifetimes in a type
// argument. So such a closure is verified, but it may not be passed (closure_dead_lifetime/full_chain.rs). Every
// closure that `fold` on a `slice::Iter` takes has such an argument (`&u8`), so the calls below are refused.
// iter_map_sum.rs passes a closure without lifetimes.

// UNSOUND if accepted (see above).
unsafe fn count_bytes<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, _x| if acc < 1000 { acc + 1 } else { acc }) //~should_fail
}

// The closure's argument types and lifetimes come from its MIR body. UNSOUND if accepted (see above).
unsafe fn first_or<'a>(it: std::slice::Iter<'a, u8>, d: u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u8_own(t, d);
    it.fold/*@::<'a, u8, u8, std_closure_<{closure 0}>>@*/(d, |acc: u8, _x: &u8| acc / 2) //~should_fail
}

// The closure body is verified, also where it is not passed: an overflow in it is reported.
unsafe fn count_bytes_overflow()
//@ req true;
//@ ens true;
{
    let _f = |acc: u64, _x: &u8| acc + 1; //~should_fail
}

// A closure that captures a variable is not verified, so it cannot be passed.
unsafe fn count_bytes_capture<'a>(it: std::slice::Iter<'a, u8>, step: u64) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    it.fold(0, |acc, _x| acc | step) //~should_fail
}

// A closure inside a generic function is not verified, so it cannot be passed.
unsafe fn count_bytes_generic<'a, T>(it: std::slice::Iter<'a, u8>, _v: T) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    it.fold(0, |acc, _x| acc | 1) //~should_fail
}

// A closure inside a function whose body is assumed correct is not verified either: the body that
// contains it is not translated, so nothing passes it.
unsafe fn or_bits_assumed<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
//@ assume_correct
{
    it.fold(0, |acc, &b| acc | (b as u64))
}

// The same closure in a verified function is verified. Its read through `&u8` gets the ghost steps that
// a function would need (see closure_shared_read.rs); without them, the read could also use the share and the
// lifetime token from the closure's contract (see try_read_through_share in verify_expr.ml). It may not be passed (see above).
unsafe fn or_bits<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, &b| acc | (b as u64)) //~should_fail
}

// byteset_create's closure (Ch21), with the shift.
unsafe fn fold_bits<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, &b| (1 << (b & 0x3f)) | a)
}

// The read gives no particular value: a shift by the byte itself may overflow.
unsafe fn fold_bits_unmasked<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, &b| (1 << b) | a) //~should_fail
}

fn main() {}
