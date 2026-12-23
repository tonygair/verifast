// A verified closure whose signature mentions a lifetime may be passed to a std function whose generic arguments name no
// type of this crate, if the caller holds a part of the token of every lifetime in those generic arguments for the whole
// call: the std function can call the closure only with those lifetimes, or with lifetimes of its own that it keeps
// alive. Every other call that passes or calls such a closure is refused (see also full_chain.rs).
//
// The must-fail cases below would be use after free if they were accepted: the closure's contract gives its body the
// token of each lifetime in its signature, and the body reads through a reference whose lifetime has ended.
#![feature(fn_traits, unboxed_closures)]

// Positive: the caller holds 'a, the lifetime of the iterator, and fold calls the closure with references at 'a.
unsafe fn fold_held<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, x: &u8| acc | (*x as u64))
}

// Positive: a dummy fraction of the token is a part of it too.
unsafe fn fold_held_dummy<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [_]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, x: &u8| acc | (*x as u64))
}

// The same, with the caller holding 'a only through the iterator: no part of 'a's token at all.
unsafe fn fold_no_token<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, x: &u8| acc | (*x as u64)) //~should_fail
}

// The iterator's lifetime 'd has ended; the ghost generic argument list names a live lifetime 'a instead. Refused: fold's
// contract is then about an Iter<'a, u8>, whose ownership the caller does not have.
unsafe fn fold_named_other<'a, 'd>(it: std::slice::Iter<'d, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'d, u8>>.own(t, it) &*& [_]lifetime_dead_token('d);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc, x: &u8| acc | (*x as u64)) //~should_fail
}

// A generic wrapper of this crate around fold: it is verified against the trusted spec of call_mut, so it could call the
// closure at any lifetime. Refused.
unsafe fn wrap<'a, F: FnMut(u64, &'a u8) -> u64>(it: std::slice::Iter<'a, u8>, f: F) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, F>@*/(0, f)
}

unsafe fn through_wrapper<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    wrap/*@::<'a, std_closure_<{closure 0}>>@*/(it, |acc, x: &u8| acc | (*x as u64)) //~should_fail
}

// A type of this crate in the generic arguments of the std function: refused, as an impl of this crate could be reached.
struct Acc { v: u64 }

unsafe fn fold_local_type<'a>(it: std::slice::Iter<'a, u8>, init: Acc) -> Acc
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it) &*& <Acc>.own(t, init);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    it.fold/*@::<'a, u8, Acc, std_closure_<{closure 0}>>@*/(init, |acc: Acc, _x: &u8| acc) //~should_fail
}

// A closure that captures a variable: verified since 2026-12-23 (closure_capture/), but the call does not name and hold the capture's
// lifetime, so it is refused. (Its body is refused too: the capture is `&&u8`, and VeriFast cannot yet read a reference through
// the share of a reference type.)
unsafe fn fold_capture<'a>(it: std::slice::Iter<'a, u8>, y: &'a u8) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    it.fold(0, |acc, x: &u8| //~should_fail
        acc | (*x as u64) | (*y as u64)) //~should_fail
}

// A nested closure: the inner closure is verified, and passing it from the outer closure to code of this crate is refused.
unsafe fn take<F>(f: F)
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    std::mem::forget(f);
    //@ leak <F>.own(t, f);
}

unsafe fn nested()
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let _outer = |n: u8| -> u8 {
        //@ close_closure_own::<{closure 1}>(_t);
        unsafe { take(|x: &u8| *x) } //~should_fail
        n
    };
}

// A closure called through a fn pointer: the coercion of a closure to a fn pointer.
unsafe fn via_fn_ptr<'d>(r: &'d u8) -> u8
//@ req thread_token(?t) &*& [_](<u8>.share('d, t, r)) &*& [_]lifetime_dead_token('d);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let g: fn(&u8) -> u8 = |x: &u8| *x; //~should_fail
    g(r)
}

// A direct call `f(r)` (Fn::call) with a reference whose lifetime has ended; the caller can reborrow r (as in full_chain.rs's
// t06). Refused.
unsafe fn direct_call_dead<'d>(r: &'d u8) -> u8
//@ req thread_token(?t) &*& [_](<u8>.share('d, t, r)) &*& [_]lifetime_dead_token('d) &*& [_]frac_borrow(?k2, ref_initialized_(r)) &*& [?q2]lifetime_token(k2);
//@ ens thread_token(t) &*& [q2]lifetime_token(k2);
//@ on_unwind_ens thread_token(t) &*& [q2]lifetime_token(k2);
{
    let f = |x: &u8| *x;
    f(r) //~should_fail
}

// The same through FnOnce::call_once with the lifetime named in a ghost generic argument list. Refused. (A direct call whose
// arguments mention a lifetime is refused also if the caller holds it: VeriFast cannot determine the lifetimes in the trait's
// arguments, G242. If that changes, such a call is one that holds the lifetimes in its generic arguments.)
unsafe fn call_once_dead<'d>(r: &'d u8) -> u8
//@ req thread_token(?t) &*& [_](<u8>.share('d, t, r)) &*& [_]lifetime_dead_token('d) &*& [_]frac_borrow(?k2, ref_initialized_(r)) &*& [?q2]lifetime_token(k2);
//@ ens thread_token(t) &*& [q2]lifetime_token(k2);
//@ on_unwind_ens thread_token(t) &*& [q2]lifetime_token(k2);
{
    let f = |x: &u8| *x;
    //@ close_closure_own::<{closure 0}>(t);
    //@ close_ref_own::<'d, u8>(r);
    //@ close_tuple_1_own::<&'d u8>(t, std_tuple_1_::<&'d u8> { 0: r });
    std::ops::FnOnce::call_once/*@::<std_closure_<{closure 0}>, std_tuple_1_<&'d u8>>@*/(f, (r,)) //~should_fail
}

// a08 (independent attack, 2026-12-18): the closure's signature names the lifetime 'e of the impl around it. VeriFast's type of
// the closure leaves 'e out (G200), and the iterator is at 'static, so fold's generic arguments mention no lifetime to hold; but
// the closure's contract gives its body the token of 'e, and rustc passes the &'static u8 as a &'e u8. So 'e is held too: refused,
// as 'e has ended.
struct A<'e> { r: &'e u8 }

impl<'e> A<'e> {
    unsafe fn parent_lifetime(it: std::slice::Iter<'static, u8>) -> u64
    //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
    //@ ens thread_token(t);
    //@ on_unwind_ens thread_token(t);
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ close u64_own(t, 0);
        //@ produce_lifetime_token_static();
        it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &'e u8| acc | (*x as u64)) //~should_fail
    }

    // The same with a part of the token of 'e: accepted.
    unsafe fn parent_lifetime_held(it: std::slice::Iter<'static, u8>) -> u64
    //@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [?qe]lifetime_token('e);
    //@ ens thread_token(t) &*& [qe]lifetime_token('e);
    //@ on_unwind_ens thread_token(t) &*& [qe]lifetime_token('e);
    {
        //@ close_closure_own::<{closure 0}>(t);
        //@ close u64_own(t, 0);
        //@ produce_lifetime_token_static();
        it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, |acc: u64, x: &'e u8| acc | (*x as u64))
    }
}

// A closure that is not itself an argument of the call, whose argument type rustc infers: the inferred lifetime has no name, so
// it cannot be held. Refused.
unsafe fn let_bound_inferred<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let f = |acc: u64, x| { let y: &u8 = x; acc | (*y as u64) };
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, f) //~should_fail
}

// The same with `x: &u8` written: the lifetime is bound in the closure's signature (the closure takes any lifetime). Accepted.
unsafe fn let_bound_annotated<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let f = |acc: u64, x: &u8| acc | (*x as u64);
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, f)
}

// r03 (round 2): the same inferred closure, made as the argument of `Some(..)` (a constructor, not a call in MIR), taken out of the
// Option and passed to fold. The closure is accepted only at the call of which it is itself an argument, so this is refused.
unsafe fn launder_inferred<'a>(it: std::slice::Iter<'a, u8>) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let o = Some(|acc: u64, x| { let y: &u8 = x; acc | (*y as u64) });
    match o {
        Some(f) => {
            //@ close_closure_own::<{closure 0}>(t);
            //@ close u64_own(t, 0);
            it.fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, f) //~should_fail
        }
        None => 0
    }
}

// r05 (round 2): an inferred closure written as fold's argument, whose body asks the inferred lifetime R to outlive 'e
// (`let (_y,): (&'e u8,) = (x,)`), 'e ended, iterator at 'static. Refused at fold: a closure whose signature has a lifetime that rustc
// inferred may not name a lifetime of the items around it (here 'e), since that could constrain the inferred lifetime outside the call.
unsafe fn body_constraint<'e>(it: std::slice::Iter<'static, u8>, _r: &'e u8) -> u64
//@ req thread_token(?t) &*& <std::slice::Iter<'static, u8>>.own(t, it) &*& [_]lifetime_dead_token('e);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ produce_lifetime_token_static();
    it.fold/*@::<'static, u8, u64, std_closure_<{closure 0}>>@*/(0, //~should_fail
        // The closure's body is refused too, for another reason: the reborrow `(x,)` needs `[_]frac_borrow(_, ref_initialized_(x))`.
        |acc: u64, x| { let (_y,): (&'e u8,) = (x,); acc | (*x as u64) }) //~should_fail
}

fn main() {}
