// verifast_options{ignore_ref_creation ignore_unwind_paths}

// A where-clause with late-bound lifetimes, such as the one implied by `F: FnMut(&u8) -> bool`
// (`for<'a> <F as FnOnce<(&'a u8,)>>::Output == bool`), gives the result type of a call `f(x)` whatever
// the lifetime of `x`. The clause says nothing about the result's value (should_fail).

unsafe fn call_pred<'x, F: FnMut(&u8) -> bool>(f: &mut F, x: &'x u8) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('x) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& [_](<u8>.share('x, t, x)) &*& [_]frac_borrow('x, ref_initialized_(x));
//@ ens thread_token(t) &*& [q]lifetime_token('x) &*& *f |-> ?f1 &*& <F>.own(t, f1);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('x) &*& *f |-> ?f1 &*& <F>.own(t, f1);
{
    //@ close_ref_own::<'x, u8>(x);
    //@ close_tuple_1_own::<&'x u8>(t, std_tuple_1_::<&'x u8> { 0: x });
    let r = f/*@::<F, (&'x u8,), 'static>@*/(x);
    //@ leak < <F as std::ops::FnOnce<(&'x u8,)>>::Output>.own(_, _);
    r
}

unsafe fn call_pred_value<'x, F: FnMut(&u8) -> bool>(f: &mut F, x: &'x u8) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('x) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& [_](<u8>.share('x, t, x)) &*& [_]frac_borrow('x, ref_initialized_(x));
//@ ens thread_token(t) &*& [q]lifetime_token('x) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& result == true; //~should_fail
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('x) &*& *f |-> ?f1 &*& <F>.own(t, f1);
{
    //@ close_ref_own::<'x, u8>(x);
    //@ close_tuple_1_own::<&'x u8>(t, std_tuple_1_::<&'x u8> { 0: x });
    let r = f/*@::<F, (&'x u8,), 'static>@*/(x);
    //@ leak < <F as std::ops::FnOnce<(&'x u8,)>>::Output>.own(_, _);
    r
}

fn main() {}
