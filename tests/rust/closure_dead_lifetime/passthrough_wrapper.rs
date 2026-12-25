// A verified closure whose signature mentions a lifetime may also be passed to a `__VeriFast_wrapper` fn of this crate that only
// hands it on, unchanged, to std functions (see `passthrough_wrapper_paths` in the Rust translator): the caller holds a part of the
// token of each lifetime in the wrapper's generic arguments for the whole call, and each std call in the wrapper that gets the
// closure holds the lifetimes in its own generic arguments, as if the closure were passed to it directly (held_lifetimes.rs).
// Ch28's `round_up` uses this for `d.iter().rposition(|&c| c != b'9')` at a lifetime that ends inside it.
// Every must-fail case below is a wrapper that could call or keep the closure, or a call that does not hold the lifetimes.

#![allow(dead_code)]
#![allow(non_snake_case)]

/*@

lem lend_shared_slice<'a, T>(s: &'a [T])
    req [_](<[T]>.share)('a, ?t, s) &*& [?q]lifetime_token('a);
    ens std::slice::slice_alive::<T>(s as *T, s.len(), std::slice::SliceShared('a, t, q));
{
    close std::slice::slice_alive::<T>(s as *T, s.len(), std::slice::SliceShared('a, t, q));
}

lem return_shared_slice<T>(p: *T, n: usize)
    req std::slice::slice_alive::<T>(p, n, std::slice::SliceShared(?k, ?t, ?q));
    ens [q]lifetime_token(k);
{
    open std::slice::slice_alive::<T>(p, n, _);
}

@*/

// The wrapper: `s.iter().rposition(p)`. Accepted (it hands p on to rposition only).
unsafe fn find__VeriFast_wrapper<'k, P: FnMut(&'k u8) -> bool>(s: &'k [u8], p: P) -> Option<usize>
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& [_](<[u8]>.share)('k, t, s) &*& <P>.own(t, p) &*& std::iter::is_verified_closure(typeid(P)) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    //@ lend_shared_slice(s);
    let mut it = s.iter/*@::<u8, 'k>@*/();
    //@ return_shared_slice(s as *u8, s.len());
    //@ std::slice::iter_own_from_share::<'k, u8>(it);
    let r = it.rposition/*@::<'k, u8, P, 'static>@*/(p);
    r
}

// Positive: the caller holds 'a.
unsafe fn find_nine<'a>(s: &'a [u8]) -> Option<usize>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    find__VeriFast_wrapper/*@::<'a, std_closure_<{closure 0}>>@*/(s, |&c| c != b'9')
}

// Positive: the same at a lifetime that ends in the caller, named by let_lft (round_up's shape).
unsafe fn find_nine_local<'a>(s: &'a [u8]) -> Option<usize>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    let r;
    {
        //@ let_lft 'b = 'a;
        r = find__VeriFast_wrapper/*@::<'b, std_closure_<{closure 0}>>@*/(s, |&c| c != b'9');
    }
    r
}

// UNSOUND if accepted: without a part of the token of 'a, 'a could end while rposition calls the closure (refused by the hold).
unsafe fn find_no_token<'a>(s: &'a [u8]) -> Option<usize>
//@ req thread_token(?t) &*& [_](<[u8]>.share)('a, t, s);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    find__VeriFast_wrapper/*@::<'a, std_closure_<{closure 0}>>@*/(s, |&c| c != b'9') //~should_fail
}

// The same body, but not named as a wrapper: refused (only `__VeriFast_wrapper` fns are looked into).
unsafe fn find_plain<'k, P: FnMut(&'k u8) -> bool>(s: &'k [u8], p: P) -> Option<usize>
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& [_](<[u8]>.share)('k, t, s) &*& <P>.own(t, p) &*& std::iter::is_verified_closure(typeid(P)) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    //@ lend_shared_slice(s);
    let mut it = s.iter/*@::<u8, 'k>@*/();
    //@ return_shared_slice(s as *u8, s.len());
    //@ std::slice::iter_own_from_share::<'k, u8>(it);
    let r = it.rposition/*@::<'k, u8, P, 'static>@*/(p);
    r
}

unsafe fn through_plain<'a>(s: &'a [u8]) -> Option<usize>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    find_plain/*@::<'a, std_closure_<{closure 0}>>@*/(s, |&c| c != b'9') //~should_fail
}

// UNSOUND if accepted: the wrapper keeps the closure (it returns it), so it could be called after 'a has ended.
unsafe fn keep__VeriFast_wrapper<'k, P: FnMut(&'k u8) -> bool>(p: P) -> P
//@ req true;
//@ ens true;
{
    p
}

unsafe fn through_keep<'a>(_s: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let _f = keep__VeriFast_wrapper/*@::<'a, std_closure_<{closure 0}>>@*/(|c: &'a u8| *c != b'9'); //~should_fail
}

// UNSOUND if accepted: the wrapper hands the closure to a function of this crate, verified against the trusted spec of call_mut.
unsafe fn sink<P>(p: P)
//@ req true;
//@ ens true;
{
    std::mem::forget(p);
}

unsafe fn sink__VeriFast_wrapper<'k, P: FnMut(&'k u8) -> bool>(p: P)
//@ req true;
//@ ens true;
{
    sink(p);
}

unsafe fn through_sink<'a>(_s: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    sink__VeriFast_wrapper/*@::<'a, std_closure_<{closure 0}>>@*/(|c: &'a u8| *c != b'9'); //~should_fail
}

// UNSOUND if accepted: the wrapper calls the closure itself (FnOnce::call_once), which is refused when the closure is passed
// directly too (G242).
unsafe fn call__VeriFast_wrapper<'k, P: FnOnce(&'k u8) -> bool>(x: &'k u8, p: P) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& <P>.own(t, p) &*& [_](<u8>.share('k, t, x)) &*& [_]frac_borrow('k, ref_initialized_(x));
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    //@ close_ref_own::<'k, u8>(x);
    //@ close_tuple_1_own::<&'k u8>(t, std_tuple_1_::<&'k u8> { 0: x });
    p(x)
}

unsafe fn through_call<'a>(x: &'a u8) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<u8>.share('a, t, x)) &*& [_]frac_borrow('a, ref_initialized_(x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    call__VeriFast_wrapper/*@::<'a, std_closure_<{closure 0}>>@*/(x, |c: &'a u8| *c != b'9') //~should_fail
}

// UNSOUND if accepted: the wrapper puts the closure in a local of another type (a tuple), from which it could take it out.
unsafe fn pair__VeriFast_wrapper<'k, P: FnMut(&'k u8) -> bool>(p: P)
//@ req true;
//@ ens true;
{
    let pair = (p, 0u8);
    std::mem::forget(pair);
}

unsafe fn through_pair<'a>(_s: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    pair__VeriFast_wrapper/*@::<'a, std_closure_<{closure 0}>>@*/(|c: &'a u8| *c != b'9'); //~should_fail
}

fn main() {}
