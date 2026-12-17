// verifast_options{ignore_ref_creation ignore_unwind_paths}

// `F: FnMut(&u8) -> bool` says that the output is bool for every lifetime of the argument (G171): the result of each call is
// owned as a bool.

unsafe fn call_two<'x, 'y, F: FnMut(&u8) -> bool>(f: &mut F, x: &'x u8, y: &'y u8) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('x) &*& [?r]lifetime_token('y) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& [_](<u8>.share('x, t, x)) &*& [_]frac_borrow('x, ref_initialized_(x)) &*& [_](<u8>.share('y, t, y)) &*& [_]frac_borrow('y, ref_initialized_(y));
//@ ens thread_token(t) &*& [q]lifetime_token('x) &*& [r]lifetime_token('y) &*& *f |-> ?f1 &*& <F>.own(t, f1);
{
    //@ close_ref_own::<'x, u8>(x);
    //@ close_tuple_1_own::<&'x u8>(t, std_tuple_1_::<&'x u8> { 0: x });
    let a = f/*@::<F, (&'x u8,), 'static>@*/(x);
    //@ leak <bool>.own(t, a);
    //@ close_ref_own::<'y, u8>(y);
    //@ close_tuple_1_own::<&'y u8>(t, std_tuple_1_::<&'y u8> { 0: y });
    let b = f/*@::<F, (&'y u8,), 'static>@*/(y);
    //@ leak <bool>.own(t, b);
    a && b
}

// Nothing is known about the output for another argument type.

unsafe fn other_argument<'x, G, F: FnMut(&u8) -> bool + FnMut(G) -> G>(f: &mut F, x: G) -> G
//@ req thread_token(?t) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& <G>.own(t, x);
//@ ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& <bool>.own(t, _) &*& <G>.own(t, result); //~should_fail
{
    //@ close_tuple_1_own::<G>(t, std_tuple_1_::<G> { 0: x });
    let r = f/*@::<F, (G,), 'static>@*/(x);
    r
}

fn main() {}
