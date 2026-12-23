// Closures whose output has a lifetime (2026-12-23).
//
// The output's lifetime is tied to that of an argument or a capture: the exporter asks the borrow checker which input region the output
// region gets its loans from (closure_ties.rs), the body is verified to return a value of that lifetime (its contract names the output
// region as that input's), and every call that relies on the closure's Fn* bound must give the output that lifetime: the exporter ties
// them for rustc's proof of the callee's bounds (callee_bounds.rs), and the ghost generic arguments must agree (neg_output_tied.rs).

// A function of this crate that only calls the closure it is given.
unsafe fn apply<'a, R, F: FnOnce((&'a mut u64, &'a mut u64)) -> R>(x: &'a mut u64, y: &'a mut u64, f: F) -> R
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <&'a mut u64>.own(t, x) &*& <&'a mut u64>.own(t, y) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <R>.own(t, result);
{
    //@ close_tuple_2_own::<&'a mut u64, &'a mut u64>(t, std_tuple_2_::<&'a mut u64, &'a mut u64> { 0: x, 1: y });
    //@ close_tuple_1_own::<(&'a mut u64, &'a mut u64)>(t, std_tuple_1_::<(&'a mut u64, &'a mut u64)> { 0: std_tuple_2_::<&'a mut u64, &'a mut u64> { 0: x, 1: y } });
    f/*@::<F, ((&'a mut u64, &'a mut u64),)>@*/((x, y))
}

// The output is the first argument: tied to it. The caller names the output's lifetime as that of the arguments.
unsafe fn first<'a>(x: &'a mut u64, y: &'a mut u64) -> &'a mut u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <&'a mut u64>.own(t, x) &*& <&'a mut u64>.own(t, y);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <&'a mut u64>.own(t, result);
{
    //@ close_closure_own::<{closure 0}>(t);
    apply/*@::<'a, &'a mut u64, std_closure_<{closure 0}>>@*/(x, y, |p| {
        //@ open_tuple_2_own::<&'_closure0 mut u64, &'_closure1 mut u64>(_t, p);
        //@ leak <&'_closure1 mut u64>.own(_t, p.1);
        //@ open_ref_mut_own::<'_closure0, u64>(_t, p.0);
        p.0
    })
}

// The output is the second argument.
unsafe fn second<'a>(x: &'a mut u64, y: &'a mut u64) -> &'a mut u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <&'a mut u64>.own(t, x) &*& <&'a mut u64>.own(t, y);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <&'a mut u64>.own(t, result);
{
    //@ close_closure_own::<{closure 0}>(t);
    apply/*@::<'a, &'a mut u64, std_closure_<{closure 0}>>@*/(x, y, |p| {
        //@ open_tuple_2_own::<&'_closure0 mut u64, &'_closure1 mut u64>(_t, p);
        //@ leak <&'_closure0 mut u64>.own(_t, p.0);
        //@ open_ref_mut_own::<'_closure1, u64>(_t, p.1);
        p.1
    })
}

// A function of this crate that only calls the closure it is given, without arguments.
unsafe fn apply_out<R, F: FnOnce() -> R>(f: F) -> R
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <R>.own(t, result);
{
    //@ close_tuple_0_own(t);
    f()
}

// The output is a reborrow of a capture: tied to the capture's lifetime, which is in VeriFast's type of the closure.
unsafe fn reborrow_capture(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t) &*& *n |-> _;
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'k mut u64> { 0: n });
        let r = apply_out/*@::<&'k mut u64, std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>@*/(|| {
            //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            &mut *n
        });
        //@ leak <&'k mut u64>.own(t, r);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, u64_full_borrow_content(t, n));
    //@ open u64_full_borrow_content(t, n)();
}

// Arguments of two lifetimes: the output is the second, at 'b. (So the tie, the translator's naming and the call's check must all
// agree on which argument it is; neg_output_tied.rs names 'a instead.)
unsafe fn apply2<'a, 'b, R, F: FnOnce((&'a mut u64, &'b mut u64)) -> R>(x: &'a mut u64, y: &'b mut u64, f: F) -> R
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& <&'a mut u64>.own(t, x) &*& <&'b mut u64>.own(t, y) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <R>.own(t, result);
{
    //@ close_tuple_2_own::<&'a mut u64, &'b mut u64>(t, std_tuple_2_::<&'a mut u64, &'b mut u64> { 0: x, 1: y });
    //@ close_tuple_1_own::<(&'a mut u64, &'b mut u64)>(t, std_tuple_1_::<(&'a mut u64, &'b mut u64)> { 0: std_tuple_2_::<&'a mut u64, &'b mut u64> { 0: x, 1: y } });
    f/*@::<F, ((&'a mut u64, &'b mut u64),)>@*/((x, y))
}

unsafe fn second_of_two<'a, 'b>(x: &'a mut u64, y: &'b mut u64) -> &'b mut u64
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& <&'a mut u64>.own(t, x) &*& <&'b mut u64>.own(t, y);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <&'b mut u64>.own(t, result);
{
    //@ close_closure_own::<{closure 0}>(t);
    apply2/*@::<'a, 'b, &'b mut u64, std_closure_<{closure 0}>>@*/(x, y, |p| {
        //@ open_tuple_2_own::<&'_closure0 mut u64, &'_closure1 mut u64>(_t, p);
        //@ leak <&'_closure0 mut u64>.own(_t, p.0);
        //@ open_ref_mut_own::<'_closure1, u64>(_t, p.1);
        p.1
    })
}

fn main() {}
