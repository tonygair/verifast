// Must-fail: closures whose output's lifetime is tied to an argument's or a capture's (see output_tied.rs). Each call below would be
// unsound if accepted: the body is verified to return a value of the tied lifetime only, but the ghost generic arguments name another
// lifetime for the output, so the caller would get, e.g., a `&'static mut u64` that is only borrowed for 'a or 'k.

unsafe fn apply<'a, R, F: FnOnce((&'a mut u64, &'a mut u64)) -> R>(x: &'a mut u64, y: &'a mut u64, f: F) -> R
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <&'a mut u64>.own(t, x) &*& <&'a mut u64>.own(t, y) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <R>.own(t, result);
{
    //@ close_tuple_2_own::<&'a mut u64, &'a mut u64>(t, std_tuple_2_::<&'a mut u64, &'a mut u64> { 0: x, 1: y });
    //@ close_tuple_1_own::<(&'a mut u64, &'a mut u64)>(t, std_tuple_1_::<(&'a mut u64, &'a mut u64)> { 0: std_tuple_2_::<&'a mut u64, &'a mut u64> { 0: x, 1: y } });
    f/*@::<F, ((&'a mut u64, &'a mut u64),)>@*/((x, y))
}

// The output is the first argument, at 'a; the caller names it 'static.
unsafe fn first_static<'a>(x: &'a mut u64, y: &'a mut u64) -> &'a mut u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <&'a mut u64>.own(t, x) &*& <&'a mut u64>.own(t, y);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <&'static mut u64>.own(t, result);
{
    //@ close_closure_own::<{closure 0}>(t);
    apply/*@::<'a, &'static mut u64, std_closure_<{closure 0}>>@*/(x, y, |p| { //~should_fail
        //@ open_tuple_2_own::<&'_closure0 mut u64, &'_closure1 mut u64>(_t, p);
        //@ leak <&'_closure1 mut u64>.own(_t, p.1);
        //@ open_ref_mut_own::<'_closure0, u64>(_t, p.0);
        p.0
    })
}

// The output is the first argument, at 'a; the caller names another lifetime 'b that it holds, which may outlive 'a.
unsafe fn first_other<'a, 'b>(x: &'a mut u64, y: &'a mut u64) -> &'a mut u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& <&'a mut u64>.own(t, x) &*& <&'a mut u64>.own(t, y);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <&'b mut u64>.own(t, result);
{
    //@ close_closure_own::<{closure 0}>(t);
    apply/*@::<'a, &'b mut u64, std_closure_<{closure 0}>>@*/(x, y, |p| { //~should_fail
        //@ open_tuple_2_own::<&'_closure0 mut u64, &'_closure1 mut u64>(_t, p);
        //@ leak <&'_closure1 mut u64>.own(_t, p.1);
        //@ open_ref_mut_own::<'_closure0, u64>(_t, p.0);
        p.0
    })
}

unsafe fn apply_out<R, F: FnOnce() -> R>(f: F) -> R
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <R>.own(t, result);
{
    //@ close_tuple_0_own(t);
    f()
}

// The output is a reborrow of the capture, at 'k; the caller names it 'static, and keeps it after 'k ends.
unsafe fn reborrow_static(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t) &*& *n |-> _ &*& <&'static mut u64>.own(t, ?r);
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'k mut u64> { 0: n });
        let r = apply_out/*@::<&'static mut u64, std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>@*/(|| { //~should_fail
            //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            &mut *n
        });
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, u64_full_borrow_content(t, n));
    //@ open u64_full_borrow_content(t, n)();
}

unsafe fn apply2<'a, 'b, R, F: FnOnce((&'a mut u64, &'b mut u64)) -> R>(x: &'a mut u64, y: &'b mut u64, f: F) -> R
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& <&'a mut u64>.own(t, x) &*& <&'b mut u64>.own(t, y) &*& <F>.own(t, f);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <R>.own(t, result);
{
    //@ close_tuple_2_own::<&'a mut u64, &'b mut u64>(t, std_tuple_2_::<&'a mut u64, &'b mut u64> { 0: x, 1: y });
    //@ close_tuple_1_own::<(&'a mut u64, &'b mut u64)>(t, std_tuple_1_::<(&'a mut u64, &'b mut u64)> { 0: std_tuple_2_::<&'a mut u64, &'b mut u64> { 0: x, 1: y } });
    f/*@::<F, ((&'a mut u64, &'b mut u64),)>@*/((x, y))
}

// The output is the second argument, at 'b; the caller names it 'a, the first argument's lifetime.
unsafe fn second_named_first<'a, 'b>(x: &'a mut u64, y: &'b mut u64) -> &'b mut u64
//@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b) &*& <&'a mut u64>.own(t, x) &*& <&'b mut u64>.own(t, y);
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <&'a mut u64>.own(t, result);
{
    //@ close_closure_own::<{closure 0}>(t);
    apply2/*@::<'a, 'b, &'a mut u64, std_closure_<{closure 0}>>@*/(x, y, |p| { //~should_fail
        //@ open_tuple_2_own::<&'_closure0 mut u64, &'_closure1 mut u64>(_t, p);
        //@ leak <&'_closure0 mut u64>.own(_t, p.0);
        //@ open_ref_mut_own::<'_closure1, u64>(_t, p.1);
        p.1
    })
}

fn main() {}
