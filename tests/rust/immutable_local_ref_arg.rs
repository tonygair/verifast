// `f(&x)` where x is an immutable local (or parameter) that needs no drop. VeriFast does not translate `&x` as a reference
// creation for such an x: it is only x's address. rustc's MIR then reborrows it for the call (`r = &x; s = &*r; f(s)`).
// That reborrow used to ask for `ref_initialized(&x)`, which no lemma makes for the address of a variable, so these calls could
// not be verified. The reborrow is now skipped as well (find_skipped_shared_refs in the MIR translator). An immutable
// parameter or local holds half of its points-to chunk: that is all a callee can get.

unsafe fn read<'a>(x: &'a char) -> char
//@ req [?f](*x |-> ?v);
//@ ens [f](*x |-> v) &*& result == v;
//@ on_unwind_ens false;
{
    *x
}

unsafe fn read_all<'a>(x: &'a char) -> char
//@ req *x |-> ?v;
//@ ens *x |-> v &*& result == v;
//@ on_unwind_ens false;
{
    *x
}

// A callee that asks for a share, as a safe function with a `&char` parameter does.
unsafe fn look<'a>(x: &'a char) -> bool
//@ req thread_token(?t) &*& [_](<char>.share(?k, t, x)) &*& [?q]lifetime_token(k);
//@ ens thread_token(t) &*& [q]lifetime_token(k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
{
    true
}

// ---- Verify ----

// A parameter, passed by reference to a call.
unsafe fn param(c: char) -> char
//@ req true;
//@ ens result == c;
//@ on_unwind_ens false;
{
    read(&c)
}

// A local.
unsafe fn local() -> char
//@ req true;
//@ ens result == 'x';
//@ on_unwind_ens false;
{
    let c = 'x';
    read(&c)
}

// Through a named reference: the reborrow at the call is implicit.
unsafe fn named(c: char) -> char
//@ req true;
//@ ens result == c;
//@ on_unwind_ens false;
{
    let r = &c;
    read(r)
}

// A share of the parameter, made from its half chunk for a lifetime k, and k ended after the call on both paths.
unsafe fn shared(c: char) -> bool
//@ req thread_token(?t) &*& char_own(t, c);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
{
    //@ let k = begin_lifetime();
    //@ close [1/2]char_full_borrow_content(t, &c)();
    //@ close scaledp(1/2, char_full_borrow_content(t, &c))();
    //@ borrow(k, scaledp(1/2, char_full_borrow_content(t, &c)));
    //@ full_borrow_into_frac(k, scaledp(1/2, char_full_borrow_content(t, &c)));
    //@ frac_borrow_implies_scaled(k, 1/2, char_full_borrow_content(t, &c));
    //@ close char_share(k, t, &c);
    //@ leak char_share(k, t, &c);
    look(&c)
    /*@ on_unwind {
        end_lifetime(k);
        borrow_end(k, scaledp(1/2, char_full_borrow_content(t, &c)));
        open scaledp(1/2, char_full_borrow_content(t, &c))();
        open char_full_borrow_content(t, &c)();
        leak [_]char_own(t, _) &*& [_]char_own(t, _);
    } @*/
    //@ end_lifetime(k);
    //@ borrow_end(k, scaledp(1/2, char_full_borrow_content(t, &c)));
    //@ open scaledp(1/2, char_full_borrow_content(t, &c))();
    //@ open char_full_borrow_content(t, &c)();
    //@ leak [_]char_own(t, _) &*& [_]char_own(t, _);
}

// ---- Refused ----

// No more permission than half: a callee that asks for all of it is refused.
unsafe fn all_of_it(c: char) -> char
//@ req true;
//@ ens result == c;
//@ on_unwind_ens false;
{
    read_all(&c) //~should_fail
}

// The value is the local's.
unsafe fn wrong_value(c: char) -> char
//@ req c != 'y';
//@ ens result == 'y'; //~should_fail
//@ on_unwind_ens false;
{
    read(&c)
}

// Without a share, a callee that asks for one is refused.
unsafe fn no_share(c: char) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token(?k);
//@ ens thread_token(t) &*& [q]lifetime_token(k);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
{
    look(&c) //~should_fail
}

// The reborrow gives no chunk: a claim that the result is an initialized reference is refused (G339).
unsafe fn reborrow_escapes() -> *const char
//@ req true;
//@ ens [_]ref_initialized(result); //~should_fail
//@ on_unwind_ens false;
{
    let c = 'x';
    let r = &c;
    let s = &*r;
    s as *const char
}

// Unchanged: a reborrow of a reference parameter still asks for ref_initialized.
unsafe fn ref_param<'a>(x: &'a char) -> char
//@ req [?f](*x |-> ?v);
//@ ens [f](*x |-> v) &*& result == v;
//@ on_unwind_ens false;
{
    read(x) //~should_fail
}

// Unchanged: `&x` of a mutable local is a reference creation, which needs the proof's ghost steps.
#[allow(unused_mut)]
unsafe fn mutable_local(mut c: char) -> char
//@ req true;
//@ ens result == c;
//@ on_unwind_ens false;
{
    read(&c) //~should_fail
}

fn main() {}
