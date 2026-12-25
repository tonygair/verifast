// A verified closure (see closure_args.rs) has no place for ghost code: it is often in the arguments of a
// macro, such as `debug_assert!`, where ghost commands are refused. So a read `*x` of a parameter x of type
// `&'r T`, with T a bool, char or integer type, gets the ghost steps that a function would need: VeriFast
// opens the fractured borrow `[_]frac_borrow('r, T_full_borrow_content(_t, x))`, which is x's ownership in
// the closure's generated contract, around the assignment that reads, and closes it after. These steps are
// checked like any ghost code. They give a fraction of the memory for that assignment only, so the closure
// can read, and nothing else.
//
// The fraction of 'r's token that these steps use comes from the closure's generated contract, which nothing
// that calls a closure provides (closure_dead_lifetime/full_chain.rs). So such a closure can be passed only to a
// std function whose generic arguments name no type of this crate, while the caller holds a part of the token of
// each lifetime in them (closure_dead_lifetime/held_lifetimes.rs); otherwise it can only be made, as in a
// `debug_assert!` whose code is not run.

// A pattern `&v` reads at the start of the closure body.
unsafe fn or_all()
//@ req true;
//@ ens true;
{
    let _f = |acc: u64, &v: &u64| acc | v;
}

// Passing that closure to `fold`: the caller holds 'a, the only lifetime in fold's generic arguments, for the whole call.
unsafe fn or_all_passed<'a>(it: std::slice::Iter<'a, u64>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u64>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u64, u64, std_closure_<{closure 0}>>@*/(0, |acc, &v| acc | v)
}

// A closure in the arguments of a macro (as in Ch28's `Big64x20::mul_pow2`, whose
// `debug_assert!(self.base[..].iter().all(|&v| v == 0))` has it). Its body is verified even where it is not called.
unsafe fn in_macro()
//@ req true;
//@ ens true;
{
    debug_assert!({ let _f = |&v: &u64| v == 0; true });
}

// UNSOUND if accepted: the same closure, with an overflow in its body.
unsafe fn in_macro_overflow()
//@ req true;
//@ ens true;
{
    debug_assert!({ let _f = |&v: &u8| v + 1 == 0; true }); //~should_fail
}

// Two reads of the same parameter, in two assignments; and a parameter of type `&i32`.
unsafe fn max_or()
//@ req true;
//@ ens true;
{
    let _f = |acc: i32, x: &i32| if *x > acc { *x } else { acc };
}

// UNSOUND if accepted: a write through the shared reference. The ghost steps are only for a read of `*x`, and
// they give only a fraction of the memory, so the write is refused.
#[allow(invalid_reference_casting)]
unsafe fn write_through_shared()
//@ req true;
//@ ens true;
{
    let _f = |acc: u64, b: &u8| {
        unsafe { *(b as *const u8 as *mut u8) = 0; } //~should_fail
        acc
    };
}

// UNSOUND if accepted: the same write, of the value just read through the reference.
#[allow(invalid_reference_casting)]
unsafe fn read_and_write_shared()
//@ req true;
//@ ens true;
{
    let _f = |acc: u64, b: &u8| {
        unsafe { *(b as *const u8 as *mut u8) = *b; } //~should_fail
        acc
    };
}

fn main() {}
