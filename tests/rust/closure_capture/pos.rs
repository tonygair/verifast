// Verified closures that capture by reference, and closures inside generic items (2026-12-23).
//
// Such a closure has the type `std_capturing_closure_N_<Id, Args, U1, .., UN>` (prelude.rsspec): Args are the type and const arguments
// of the items around it, U1..UN the types of its captures, with their lifetimes. Its ownership is that of its captures. Its body is
// verified once, for all instantiations, against the contract generated for its signature; each region of its captures is a lifetime
// parameter of that contract, whose token the body gets. No `Fn*::call*` asks for these tokens, so a call that passes such a closure
// must hold them for the whole call, as for the lifetimes of a closure's signature (closure_dead_lifetime/): the capture lifetimes are
// in the closure's type, so they are in the call's generic arguments, which the caller must name. A closure whose signature mentions
// no lifetime may also be passed to a function of this crate (see closures_with_sig_lifetimes_paths in vf_mir_translator.ml).

// A closure inside a generic function, capturing nothing: it is told apart from itself at other instantiations by T.
unsafe fn count_generic<'a, T>(it: std::slice::Iter<'a, u8>, _v: T) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it) &*& <T>.own(t, _v);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close u64_own(t, 0);
    //@ close <std_capturing_closure_0_<{closure 0}, std_closure_args_<T, ()>>>.own(t, std_capturing_closure_0_::<{closure 0}, std_closure_args_<T, ()>> {});
    it.fold/*@::<'a, u8, u64, std_capturing_closure_0_<{closure 0}, std_closure_args_<T, ()>>>@*/(0, |acc, _x| acc | 1)
}

// A closure that captures `&mut u64` (FnMut), passed to fold. The caller lends `*n` for k, holds k for the call, and ends it after.
// The body opens its capture's borrow with the token of its capture lifetime, which its contract gives it.
unsafe fn count_mut<'a>(it: std::slice::Iter<'a, u8>, n: &mut u64) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <std::slice::Iter<'a, u8>>.own(t, it) &*& *n |-> ?n0;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *n |-> ?n1;
{
    //@ close u64_own(t, 0);
    //@ let k = begin_lifetime();
    let r;
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'k mut u64> { 0: n });
        r = it.fold/*@::<'a, u8, u64, std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>@*/(0, |acc, _x| {
            //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
            //@ open u64_full_borrow_content(_t, c.0)();
            *n = 1;
            //@ close u64_full_borrow_content(_t, c.0)();
            //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
            //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ close <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, c);
            acc
        });
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, u64_full_borrow_content(t, n));
    //@ open u64_full_borrow_content(t, n)();
    r
}

// A function of this crate that calls the closure it is given.
unsafe fn apply<F: FnMut() -> u64>(mut f: F) -> u64
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
{
    //@ close_tuple_0_own(t);
    let r = f();
    //@ leak <u64>.own(t, r);
    r
}

// A capturing closure whose signature mentions no lifetime may be passed to a function of this crate (the caller holds its capture
// lifetime k for the call). Inside a generic function, with Args = T.
unsafe fn set_via_apply<T>(n: &mut u64, _v: T)
//@ req thread_token(?t) &*& *n |-> ?n0 &*& <T>.own(t, _v);
//@ ens thread_token(t) &*& *n |-> _;
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, std_closure_args_<T, ()>, &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, std_closure_args_<T, ()>, &'k mut u64> { 0: n });
        apply/*@::<std_capturing_closure_1_<{closure 0}, std_closure_args_<T, ()>, &'k mut u64>>@*/(|| {
            //@ open <std_capturing_closure_1_<{closure self}, std_closure_args_<T, ()>, &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
            //@ open u64_full_borrow_content(_t, c.0)();
            *n = 7;
            //@ close u64_full_borrow_content(_t, c.0)();
            //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
            //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ close <std_capturing_closure_1_<{closure self}, std_closure_args_<T, ()>, &'_closure_cap0 mut u64>>.own(_t, c);
            0
        });
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, u64_full_borrow_content(t, n));
    //@ open u64_full_borrow_content(t, n)();
}

fn main() {}
