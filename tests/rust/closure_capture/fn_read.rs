// An `Fn` closure whose captures are all shared references reads them through its shared environment (2026-12-23). Its type is
// std_shared_capturing_closure_N_<Id, Args, 'c1, X1, ..> (prelude.rsspec): sharing it fixes its value for the sharing lifetime, so a
// read of a capture is the step open_frac_borrow, read, close_frac_borrow (try_read_closure_field_through_share in verify_expr.ml),
// and the capture's share is in the closure's ownership, so a read through it finds it.

unsafe fn or_step<'a, 's>(it: std::slice::Iter<'a, u8>, step: &'s u64) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?qs]lifetime_token('s) &*& <std::slice::Iter<'a, u8>>.own(t, it) &*& [_]u64_share('s, t, step) &*& [_]frac_borrow('s, ref_initialized_(step));
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [qs]lifetime_token('s);
{
    //@ close u64_own(t, 0);
    //@ close <std_shared_capturing_closure_1_<{closure 0}, (), 's, u64>>.own(t, std_shared_capturing_closure_1_::<{closure 0}, (), 's, u64> { 0: step });
    //@ let g = open_frac_borrow('s, ref_initialized_(step), qs/2);
    //@ open [g]ref_initialized_::<u64>(step)();
    let r = it.fold/*@::<'a, u8, u64, std_shared_capturing_closure_1_<{closure 0}, (), 's, u64>>@*/(0, |acc, _x| acc | *step);
    //@ close [g]ref_initialized_::<u64>(step)();
    //@ close_frac_borrow(g, ref_initialized_(step));
    r
}

fn main() {}
