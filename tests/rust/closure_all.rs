// `Iterator::all` on a `slice::Iter` with a verified closure whose signature mentions a lifetime (`|&v| ..` takes a `&u64`),
// as in Ch28's `Big::is_zero`. The closure is passed to a std function while the caller holds a part of the token of the
// iterator's lifetime (see closure_dead_lifetime/held_lifetimes.rs); its body is verified against the contract of a safe
// function with its signature. `all`'s contract (std/lib.rsspec) is that of a safe function, as `fold`'s.

#![allow(dead_code)]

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

// Accepted: Big::is_zero's shape.
unsafe fn all_zero<'a>(s: &'a [u64]) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u64]>.share)('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ lend_shared_slice(s);
    let mut it = s.iter/*@::<u64, 'a>@*/();
    //@ return_shared_slice(s as *u64, s.len());
    //@ std::slice::iter_own_from_share::<'a, u64>(it);
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    it.all/*@::<'a, u64, std_closure_<{closure 0}>, 'static>@*/(|&v| v == 0)
}

// Accepted: the same over bytes, with another closure.
unsafe fn all_small<'a>(s: &'a [u8]) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ lend_shared_slice(s);
    let mut it = s.iter/*@::<u8, 'a>@*/();
    //@ return_shared_slice(s as *u8, s.len());
    //@ std::slice::iter_own_from_share::<'a, u8>(it);
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    it.all/*@::<'a, u8, std_closure_<{closure 0}>, 'static>@*/(|&c| c < 10)
}

// UNSOUND if accepted: the contract says nothing about the answer.
unsafe fn all_claims_true<'a>(s: &'a [u64]) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u64]>.share)('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == true;  //~should_fail
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ lend_shared_slice(s);
    let mut it = s.iter/*@::<u64, 'a>@*/();
    //@ return_shared_slice(s as *u64, s.len());
    //@ std::slice::iter_own_from_share::<'a, u64>(it);
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    it.all/*@::<'a, u64, std_closure_<{closure 0}>, 'static>@*/(|&v| v == 0)
}

// UNSOUND if accepted: the closure's body is verified, here an overflow.
unsafe fn all_overflow<'a>(s: &'a [u8]) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, s);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ lend_shared_slice(s);
    let mut it = s.iter/*@::<u8, 'a>@*/();
    //@ return_shared_slice(s as *u8, s.len());
    //@ std::slice::iter_own_from_share::<'a, u8>(it);
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    it.all/*@::<'a, u8, std_closure_<{closure 0}>, 'static>@*/(|&c| c + 1 == 0) //~should_fail
}

// UNSOUND if accepted: an iterator that is not owned (its elements need not be there).
unsafe fn all_not_owned<'a>(it0: std::slice::Iter<'a, u64>) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let mut it = it0;
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    it.all/*@::<'a, u64, std_closure_<{closure 0}>, 'static>@*/(|&v| v == 0) //~should_fail
}

// UNSOUND if accepted: without a part of the token of 'a, 'a could end while `all` calls the closure (refused by the hold).
unsafe fn all_no_token<'a>(it0: std::slice::Iter<'a, u64>) -> bool
//@ req thread_token(?t) &*& <std::slice::Iter<'a, u64>>.own(t, it0);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let mut it = it0;
    //@ close_closure_own::<{closure 0}>(t);
    //@ std::iter::closure_is_verified::<{closure 0}>();
    it.all/*@::<'a, u64, std_closure_<{closure 0}>, 'static>@*/(|&v| v == 0) //~should_fail
}

fn main() {}
