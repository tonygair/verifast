// UNSOUND if accepted: a verified closure whose signature mentions a lifetime, put in a Box and called as a trait object.
// The type of the trait object no longer names the closure, so the rule for calls that pass or call such a closure (see
// held_lifetimes.rs) would not see the call `b(r)`. VeriFast refuses trait object types.

unsafe fn via_dyn<'d>(r: &'d u8) -> u8
//@ req thread_token(?t) &*& [_](<u8>.share('d, t, r)) &*& [_]lifetime_dead_token('d);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let f = |x: &u8| *x;
    //@ close_closure_own::<{closure 0}>(t);
    let b: Box<dyn Fn(&u8) -> u8> = Box::new(f);
    b(r)
}

fn main() {}
