// An explicit spec on a safe trait required function. Generic code calls the function through it.
// Since any safe implementation, possibly one in another crate, is only known to satisfy the
// generated contract, the explicit spec must follow from the generated contract; this is checked. So is the
// converse, since any safe code can call the function.

trait Strategy {
    fn use_early_reject() -> bool;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread);
    //@ on_unwind_ens thread_token(currentThread);

    fn step(a: u8) -> u8;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread);
    //@ on_unwind_ens thread_token(currentThread);

    // A stronger precondition than the generated one is not accepted: safe code can call the function with any `a`
    // (see safe_trait_fn_spec_callers.rs).
    fn shrink(a: u8) -> u8; //~should_fail
    //@ req thread_token(currentThread) &*& a < 10;
    //@ ens thread_token(currentThread);
    //@ on_unwind_ens thread_token(currentThread);
}

struct Early;

impl Strategy for Early {
    fn use_early_reject() -> bool {
        true
    }
    fn step(a: u8) -> u8 {
        a
    }
    fn shrink(a: u8) -> u8 {
        a / 2
    }
}

unsafe fn run<S: Strategy>(a: u8) -> u8
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
//@ on_unwind_ens thread_token(currentThread);
{
    if S::use_early_reject() {
        S::step(a)
    } else {
        S::shrink(3)
    }
}

trait Bad {
    // Not implied by the generated contract: a safe implementation may return a negative value.
    fn non_negative() -> i32;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& 0 <= result; //~should_fail
    //@ on_unwind_ens thread_token(currentThread);

    // Does not provide what the generated contract requires (the thread token).
    fn no_token(a: u8) -> u8; //~should_fail
    //@ req true;
    //@ ens true;
}

fn main() {
    unsafe {
        run::<Early>(5);
    }
}
