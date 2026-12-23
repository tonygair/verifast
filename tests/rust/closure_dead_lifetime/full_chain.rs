// UNSOUND if accepted: use after free through a verified closure (adversarial check of 2026-12-11).
//
// A verified closure's generated contract gives its body [q]lifetime_token('r) for each lifetime 'r in its arguments,
// but nothing that calls a closure asks its caller for that token: FnOnce::call_once, FnMut::call_mut and Fn::call ask
// only for <Args>.own(t, args), and std functions such as Option::map do not ask for the lifetimes in their type
// arguments either. So a caller whose lifetime 'k has ended, and whose memory behind r: &'k u8 has been freed, could
// call a closure that reads *r. Such a closure (one whose arguments or output mention a lifetime) is still verified,
// but a call that passes it, or calls it, is refused, unless it is a call of a std function whose generic arguments
// name no type of this crate and the caller holds a part of the token of every lifetime in them for the whole call
// (held_lifetimes.rs). Each call below is refused: apply, apply2 and apply_sugar are code of this crate, and the
// direct call_once and Option::map are refused before that rule applies.
#![feature(fn_traits, unboxed_closures)]

// Makes a reference r whose lifetime 'k has ended and whose memory has been freed, with r's ownership at 'k.
unsafe fn dangling<'k>() -> &'k u8
//@ req thread_token(?t) &*& lifetime_token('k);
//@ ens thread_token(t) &*& [_](<u8>.share('k, t, result));
//@ on_unwind_ens thread_token(t);
{
    //@ close drop_perm::<u8>(false, True, t, 5);
    let b = Box::new(5u8);
    //@ open drop_perm(_, _, _, _);
    let p = Box::into_raw(b);
    //@ produce_type_interp::<u8>();
    //@ close u8_full_borrow_content(t, p)();
    //@ borrow('k, u8_full_borrow_content(t, p));
    //@ share_full_borrow::<u8>('k, t, p);
    //@ let r0 = precreate_ref(p);
    //@ init_ref_share::<u8>('k, t, r0);
    //@ let fr = open_frac_borrow('k, ref_initialized_(r0), 1/2);
    //@ open [fr]ref_initialized_::<u8>(r0)();
    let r: &'k u8 = &*p;
    //@ close [fr]ref_initialized_::<u8>(r0)();
    //@ close_frac_borrow(fr, ref_initialized_(r0));
    //@ end_lifetime('k);
    //@ borrow_end('k, u8_full_borrow_content(t, p));
    //@ open u8_full_borrow_content(t, p)();
    //@ to_u8s_(p);
    std::alloc::dealloc(p as *mut u8, std::alloc::Layout::new::<u8>());
    //@ leak type_interp::<u8>();
    r
}

// Calls f through FnOnce::call_once, whose spec does not ask for 'k. Since 2026-12-23 such a call is refused here too: F is a type
// parameter that this fn only calls (fnCalledTypeParams), so a closure with signature lifetimes may be passed to it, and each call of
// F must hold the lifetimes in its generic arguments; this fn holds no part of 'k.
unsafe fn apply<'k, F: FnOnce<(&'k u8,), Output = u8>>(f: F, args: (&'k u8,)) -> u8
//@ req thread_token(?t) &*& <F>.own(t, f) &*& [_](<u8>.share('k, t, args.0));
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_ref_own::<'k, u8>(args.0);
    //@ close_tuple_1_own::<&'k u8>(t, args);
    let v = f.call_once(args); //~should_fail
    //@ leak <u8>.own(t, v);
    v
}

unsafe fn apply2<'k, F: FnOnce<(&'k u8, &'k u8), Output = u8>>(f: F, args: (&'k u8, &'k u8)) -> u8
//@ req thread_token(?t) &*& <F>.own(t, f) &*& [_](<u8>.share('k, t, args.0)) &*& [_](<u8>.share('k, t, args.1));
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ close_ref_own::<'k, u8>(args.0);
    //@ close_ref_own::<'k, u8>(args.1);
    //@ close_tuple_2_own::<&'k u8, &'k u8>(t, args);
    let v = f.call_once(args); //~should_fail
    //@ leak <u8>.own(t, v);
    v
}

// A read *x in the closure body (attack t10).
unsafe fn read<'k>() -> u8
//@ req thread_token(?t) &*& lifetime_token('k);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let r = dangling::<'k>();
    let f = |x: &u8| *x;
    //@ close_closure_own::<{closure 0}>(t);
    let args = (r,);
    apply/*@::<'k, std_closure_<{closure 0}>>@*/(f, args) //~should_fail
}

// Two parameters with one lifetime, both read in one assignment (t15).
unsafe fn two_params<'k>() -> u8
//@ req thread_token(?t) &*& lifetime_token('k);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let r = dangling::<'k>();
    let f = |x: &u8, y: &u8| -> u8 { *x | *y };
    //@ close_closure_own::<{closure 0}>(t);
    let args = (r, r);
    apply2/*@::<'k, std_closure_<{closure 0}>>@*/(f, args) //~should_fail
}

// t08: no allocation needed; the caller only has r's ownership at a lifetime that has ended.
unsafe fn dead_lifetime<'k>(r: &'k u8) -> u8
//@ req thread_token(?t) &*& [_](<u8>.share('k, t, r)) &*& [_]lifetime_dead_token('k);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let f = |x: &u8| *x;
    //@ close_closure_own::<{closure 0}>(t);
    let args = (r,);
    apply/*@::<'k, std_closure_<{closure 0}>>@*/(f, args) //~should_fail
}

// t06: as t08, with `f(r)` in the callee (FnOnce sugar).
unsafe fn apply_sugar<'k, F: FnOnce(&'k u8) -> u8>(f: F, r: &'k u8) -> u8
//@ req thread_token(?t) &*& <F>.own(t, f) &*& [_](<u8>.share('k, t, r)) &*& [_]lifetime_dead_token('k) &*& [_]frac_borrow(?k2, ref_initialized_(r)) &*& [?q2]lifetime_token(k2);
//@ ens thread_token(t) &*& [q2]lifetime_token(k2);
//@ on_unwind_ens thread_token(t) &*& [q2]lifetime_token(k2);
{
    //@ close_ref_own::<'k, u8>(r);
    //@ close_tuple_1_own::<&'k u8>(t, std_tuple_1_::<&'k u8> { 0: r });
    let v = f(r); //~should_fail
    //@ leak <u8>.own(t, v);
    v
}

unsafe fn dead_lifetime_sugar<'k>(r: &'k u8) -> u8
//@ req thread_token(?t) &*& [_](<u8>.share('k, t, r)) &*& [_]lifetime_dead_token('k) &*& [_]frac_borrow(?k2, ref_initialized_(r)) &*& [?q2]lifetime_token(k2);
//@ ens thread_token(t) &*& [q2]lifetime_token(k2);
//@ on_unwind_ens thread_token(t) &*& [q2]lifetime_token(k2);
{
    let f = |x: &u8| *x;
    //@ close_closure_own::<{closure 0}>(t);
    apply_sugar/*@::<'k, std_closure_<{closure 0}>>@*/(f, r) //~should_fail
}

// FnOnce::call_once on the closure itself, in the function that makes it.
unsafe fn direct_call_once<'k>() -> u8
//@ req thread_token(?t) &*& lifetime_token('k);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let r = dangling::<'k>();
    let f = |x: &u8| *x;
    let args = (r,);
    f.call_once(args) //~should_fail
}

// A std function that calls the closure with a value that the caller gives: Option::map.
unsafe fn option_map<'k>() -> Option<u8>
//@ req thread_token(?t) &*& lifetime_token('k);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    let r = dangling::<'k>();
    Some(r).map(|x: &u8| *x) //~should_fail
}

fn main() {}
