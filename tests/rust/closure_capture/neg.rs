// Must-fail cases for closures that capture, and closures in generic items (see pos.rs). Each `//~should_fail` line must be refused.
// The closure bodies are correct (their ghost steps are those of pos.rs), so that what is refused is the call, on its own line.

unsafe fn apply<F: FnMut() -> u64>(mut f: F) -> u64
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
{
    //@ close_tuple_0_own(t);
    let r = f();
    //@ leak <u64>.own(t, r);
    r
}

unsafe fn keep<F>(f: F) -> F
//@ req true;
//@ ens result == f;
{
    f
}

unsafe fn apply_ref<F: FnMut(&u8) -> u64>(f: F) -> u64
//@ req thread_token(?t) &*& <F>.own(t, f);
//@ ens thread_token(t);
{
    //@ assume(false);
    0
}

// UNSOUND if accepted: the caller does not hold the capture's lifetime 'a (it has no part of its token), so 'a could end during the
// call and the body would use a borrow that is over.
unsafe fn not_held<'a>(n: &'a mut u64)
//@ req thread_token(?t) &*& <&'a mut u64>.own(t, n);
//@ ens thread_token(t);
{
    //@ close <std_capturing_closure_1_<{closure 0}, (), &'a mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'a mut u64> { 0: n });
    apply/*@::<std_capturing_closure_1_<{closure 0}, (), &'a mut u64>>@*/(|| { //~should_fail
        //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
        //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
        //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
        //@ open u64_full_borrow_content(_t, c.0)();
        *n = 1;
        //@ close u64_full_borrow_content(_t, c.0)();
        //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
        //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
        //@ close <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, c);
        0
    });
    //@ assume(false);
}

// UNSOUND if accepted: the closure outlives its capture's lifetime: made in the block of `let_lft 'k`, kept, called after k has ended.
// (Inside the block k cannot end: let_lft holds back a part of its token. After it, no type may name 'k (G320), so the call cannot name
// the lifetimes of the closure's type, which it must hold.)
unsafe fn escapes(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t);
{
    //@ let k = begin_lifetime();
    let f;
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'k mut u64> { 0: n });
        f = keep/*@::<std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>@*/(|| {
            //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
            //@ open u64_full_borrow_content(_t, c.0)();
            *n = 1;
            //@ close u64_full_borrow_content(_t, c.0)();
            //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
            //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ close <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, c);
            0
        });
    }
    //@ end_lifetime(k);
    apply(f); //~should_fail
    //@ assume(false);
}


// UNSOUND if accepted: two closures of different types confused (the ghost type argument names closure 0, the argument is closure 1).
unsafe fn confused(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t);
{
    let _g = || 5u64;
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'k mut u64> { 0: n });
        apply/*@::<std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>@*/(|| { //~should_fail
            //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
            //@ open u64_full_borrow_content(_t, c.0)();
            *n = 1;
            //@ close u64_full_borrow_content(_t, c.0)();
            //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
            //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ close <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, c);
            0
        });
    }
    //@ assume(false);
}

// UNSOUND if accepted: a generic closure taken for its instantiation at another type (u8 for T).
unsafe fn generic_confused<T>(n: &mut u64, _v: T)
//@ req thread_token(?t) &*& *n |-> ?n0 &*& <T>.own(t, _v);
//@ ens thread_token(t);
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, std_closure_args_<u8, ()>, &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, std_closure_args_<u8, ()>, &'k mut u64> { 0: n });
        apply/*@::<std_capturing_closure_1_<{closure 0}, std_closure_args_<u8, ()>, &'k mut u64>>@*/(|| { //~should_fail
            //@ open <std_capturing_closure_1_<{closure self}, std_closure_args_<T, ()>, &'_closure_cap0 mut u64>>.own(_t, ?c);
            //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
            //@ open u64_full_borrow_content(_t, c.0)();
            *n = 1;
            //@ close u64_full_borrow_content(_t, c.0)();
            //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
            //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
            //@ close <std_capturing_closure_1_<{closure self}, std_closure_args_<T, ()>, &'_closure_cap0 mut u64>>.own(_t, c);
            0
        });
    }
    //@ assume(false);
}

// UNSOUND if accepted: the capture is `&mut u64`, but the ghost type says `&u64` (whose ownership is only a share).
unsafe fn wrong_capture_type(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0 &*& [_]u64_share('static, t, n);
//@ ens thread_token(t);
{
    //@ close_ref_own::<'static, u64>(n);
    //@ close <std_capturing_closure_1_<{closure 0}, (), &'static u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'static u64> { 0: n });
    apply/*@::<std_capturing_closure_1_<{closure 0}, (), &'static u64>>@*/(|| { //~should_fail
        //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
        //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
        //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
        //@ open u64_full_borrow_content(_t, c.0)();
        *n = 1;
        //@ close u64_full_borrow_content(_t, c.0)();
        //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
        //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
        //@ close <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, c);
        0
    });
    //@ assume(false);
}

// UNSOUND if accepted: a capturing closure whose signature mentions a lifetime, passed to a function of this crate. That function
// chooses the lifetime of the reference it passes, in its ghost code, and could choose one that it has ended.
unsafe fn sig_lifetime_local(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t);
{
    apply_ref(|_y: &u8| { //~should_fail
        //@ open <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, ?c);
        //@ open_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
        //@ open_full_borrow(_q__closure_cap0, '_closure_cap0, u64_full_borrow_content(_t, c.0));
        //@ open u64_full_borrow_content(_t, c.0)();
        *n = 1;
        //@ close u64_full_borrow_content(_t, c.0)();
        //@ close_full_borrow(u64_full_borrow_content(_t, c.0));
        //@ close_ref_mut_own::<'_closure_cap0, u64>(_t, c.0);
        //@ close <std_capturing_closure_1_<{closure self}, (), &'_closure_cap0 mut u64>>.own(_t, c);
        0
    });
    //@ assume(false);
}

// A capture by value of a non-reference (a `move` closure): its body is not verified, so it cannot be passed.
unsafe fn by_value(m: u64)
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    apply(move || m); //~should_fail
    //@ assume(false);
}

// UNSOUND if accepted: the body writes through its capture without opening the capture's borrow.
unsafe fn body_without_borrow(n: &mut u64)
//@ req thread_token(?t) &*& *n |-> ?n0;
//@ ens thread_token(t);
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'k = k;
        //@ close u64_full_borrow_content(t, n)();
        //@ borrow(k, u64_full_borrow_content(t, n));
        //@ close_ref_mut_own::<'k, u64>(t, n);
        //@ close <std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>.own(t, std_capturing_closure_1_::<{closure 0}, (), &'k mut u64> { 0: n });
        apply/*@::<std_capturing_closure_1_<{closure 0}, (), &'k mut u64>>@*/(|| {
            *n = 1; //~should_fail
            0
        });
    }
    //@ assume(false);
}

fn main() {}
