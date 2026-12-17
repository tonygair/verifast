// A ghost command between an expression and the `;` that ends its statement (`return e /*@ .. @*/;`,
// `let x = e /*@ .. @*/;`) runs after `e` is evaluated; the statement keeps `e`'s value.

/*@

pred p() = true;
pred q() = true;

lem p_to_q()
    req p();
    ens q();
{
    open p();
    close q();
}

@*/

unsafe fn g() -> u8
//@ req p();
//@ ens p() &*& result == 7;
{
    7
}

// After the value of a `return`, before the function returns.
unsafe fn return_call() -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    return g() /*@ p_to_q(); @*/;
}

// The same with line comments, the `;` on its own line; and after the value of a `let`.
unsafe fn return_call_lines(c: bool) -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    if c {
        return g()
            //@ p_to_q();
        ;
    }
    let r = g() /*@ p_to_q(); @*/;
    r
}

struct S {
    x: u8,
}

impl S {
    unsafe fn get(&self) -> u8
    //@ req [?f](*self).x |-> ?v;
    //@ ens [f](*self).x |-> v &*& result == v;
    {
        self.x
    }
}

// The shape that needs it: a shared borrow of `*s` (s: &mut S) inside a return expression, ended after
// the value is computed.
unsafe fn return_borrow(s: &mut S) -> u8
//@ req *s |-> ?v;
//@ ens *s |-> v &*& result == v.x;
{
    //@ let r = precreate_ref(s);
    //@ init_ref_readonly(r, 1/2);
    //@ open_points_to(r);
    return s.get()
        //@ close_points_to(r, 1/2);
        //@ end_ref_readonly(r);
    ;
}

// Without the ghost command the borrow cannot be ended and half of `*s` is missing at the return.
unsafe fn return_borrow_not_ended(s: &mut S) -> u8
//@ req *s |-> ?v;
//@ ens *s |-> v &*& result == v.x; //~should_fail
{
    //@ let r = precreate_ref(s);
    //@ init_ref_readonly(r, 1/2);
    //@ open_points_to(r);
    return s.get();
}

// The ghost command runs after the call: before it, q() is not available.
unsafe fn ghost_runs_after_call() -> u8
//@ req p();
//@ ens q() &*& result == 7;
{
    return g() /*@ open q(); @*/; //~should_fail
}

// The function returns the value of `e`.
unsafe fn value_kept() -> u8
//@ req p();
//@ ens q() &*& result == 8; //~should_fail
{
    return g() /*@ p_to_q(); @*/;
}

// After `return` without a value, the ghost command keeps the statement tag (it runs before the return).
unsafe fn bare_return()
//@ req p();
//@ ens q();
{
    //@ p_to_q();
    return /*@ assert q(); @*/;
}

fn main() {
    unsafe {
        //@ close p();
        return_call();
        //@ open q();
    }
}
