// ATTACK w1: a `__VeriFast_wrapper` whose body hands its closure argument to no call at all, but calls a function of this crate,
// `callit::<'k, P>`, with the type parameter in its generic arguments and the closure's address (a `*mut u8`, which mentions no
// type parameter). `body_is_passthrough_wrapper` checks the callee only for calls that are handed a type-parameter argument, so
// the wrapper counts as passthrough, and the caller may pass a closure whose signature mentions a lifetime. `callit` (generic
// code of this crate, verified only against FnOnce::call_once's spec) then calls the closure: what the builder's own
// `call__VeriFast_wrapper` must-fail case calls "UNSOUND if accepted". The same call of `callit` made directly is refused
// (`control`).
#![allow(dead_code)]

unsafe fn callit<'k, P: Copy + FnOnce(&'k u8) -> u8>(raw: *mut u8, r: &'k u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& *(raw as *P) |-> ?p &*& <P>.own(t, p) &*& [_](<u8>.share('k, t, r)) &*& [_]frac_borrow('k, ref_initialized_(r));
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    let pp = raw as *mut P;
    let f = *pp;
    //@ close_ref_own::<'k, u8>(r);
    //@ close_tuple_1_own::<&'k u8>(t, std_tuple_1_::<&'k u8> { 0: r });
    let v = f(r);
    //@ leak <u8>.own(t, v);
    //@ leak *(raw as *P) |-> _;
    v
}

// The wrapper: the closure argument is not used; the closure's address goes to callit.
unsafe fn smuggle__VeriFast_wrapper<'k, P: Copy + FnOnce(&'k u8) -> u8>(_p: P, raw: *mut u8, r: &'k u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& <P>.own(t, _p) &*& *(raw as *P) |-> ?p2 &*& <P>.own(t, p2) &*& [_](<u8>.share('k, t, r)) &*& [_]frac_borrow('k, ref_initialized_(r));
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    //@ leak <P>.own(t, _p);
    callit::<'k, P>(raw, r)
}

unsafe fn attack<'k>(r: &'k u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& [_](<u8>.share('k, t, r)) &*& [_]frac_borrow('k, ref_initialized_(r));
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    let mut c = |x: &'k u8| *x;
    //@ close_closure_own::<{closure 0}>(t);
    //@ close drop_perm::<std_closure_<{closure 0}>>(false, True, t, c);
    let raw = Box::into_raw(Box::new(c)) as *mut u8;
    //@ open drop_perm(_, _, _, _);
    //@ if std::mem::size_of::<std_closure_<{closure 0}>>() != 0 { leak std::alloc::alloc_block(_, _); }
    //@ assert *(raw as *std_closure_<{closure 0}>) |-> _;
    //@ close_closure_own::<{closure 0}>(t);
    smuggle__VeriFast_wrapper/*@::<'k, std_closure_<{closure 0}>>@*/(c, raw, r)  //~should_fail
}

unsafe fn control<'k>(r: &'k u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& [_](<u8>.share('k, t, r)) &*& [_]frac_borrow('k, ref_initialized_(r));
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    let mut c = |x: &'k u8| *x;
    //@ close_closure_own::<{closure 0}>(t);
    //@ close drop_perm::<std_closure_<{closure 0}>>(false, True, t, c);
    let raw = Box::into_raw(Box::new(c)) as *mut u8;
    //@ open drop_perm(_, _, _, _);
    //@ if std::mem::size_of::<std_closure_<{closure 0}>>() != 0 { leak std::alloc::alloc_block(_, _); }
    //@ assert *(raw as *std_closure_<{closure 0}>) |-> _;
    //@ close_closure_own::<{closure 0}>(t);
    smuggle_plain/*@::<'k, std_closure_<{closure 0}>>@*/(c, raw, r) //~should_fail
}

// Control: the same body as the wrapper, under another name.
unsafe fn smuggle_plain<'k, P: Copy + FnOnce(&'k u8) -> u8>(_p: P, raw: *mut u8, r: &'k u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('k) &*& <P>.own(t, _p) &*& *(raw as *P) |-> ?p2 &*& <P>.own(t, p2) &*& [_](<u8>.share('k, t, r)) &*& [_]frac_borrow('k, ref_initialized_(r));
//@ ens thread_token(t) &*& [q]lifetime_token('k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('k);
{
    //@ leak <P>.own(t, _p);
    callit::<'k, P>(raw, r)
}

fn main() {}
