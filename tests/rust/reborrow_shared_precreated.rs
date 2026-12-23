// A shared reborrow `&*r` of a shared reference r is the same operation as `&*(r as *const T)`. VeriFast verifies the
// latter with create_ref, which needs a reference precreated for the place and initialized by the proof
// (precreate_ref, then init_ref_readonly or init_ref_share). The reborrow rule instead needs ref_initialized of r
// itself, which a proof cannot make for a reference it receives, such as a parameter. So if the proof has precreated a
// reference for the place, the reborrow is verified with create_ref; otherwise with the reborrow rule, as before.
// Nothing new is trusted: the verifier picks one of the two existing contracts of aliasing.rsspec. Not for a struct
// with an UnsafeCell (G258), for which a raw pointer needs create_ref_cell_struct_raw. Only for r an immutable parameter:
// for a local r it would accept a reborrow of a local whose block has ended (G247, G339; dead_local below).
// Since Ch16, a local r with a precreated reference gets create_ref_shared (aliasing.rsspec, TRUSTED), which also asks for
// a share of the place for a living lifetime: dead_local and local_copy below are refused by that (see ch16_clone_reborrow.rs).

#![allow(dead_code)]

use std::cell::Cell;

unsafe fn peek<'a>(v: &'a u8) -> u8
//@ req [?f](*v |-> ?a);
//@ ens [f](*v |-> a) &*& result == a;
{
    *v
}

// An explicit reborrow (`&*x`) of a parameter.
unsafe fn explicit<'b>(x: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ open u8_share('b, t, x);
    //@ let f = open_frac_borrow('b, u8_full_borrow_content(t, x), q);
    //@ open u8_full_borrow_content(t, x)();
    //@ let p = precreate_ref(x);
    //@ init_ref_readonly(p, 1/2);
    let r = peek(&*x);
    //@ end_ref_readonly(p);
    //@ close [f]u8_full_borrow_content(t, x)();
    //@ close_frac_borrow(f, u8_full_borrow_content(t, x));
    r
}

// An implicit reborrow (the argument `x`) of a parameter.
unsafe fn implicit<'b>(x: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ open u8_share('b, t, x);
    //@ let f = open_frac_borrow('b, u8_full_borrow_content(t, x), q);
    //@ open u8_full_borrow_content(t, x)();
    //@ let p = precreate_ref(x);
    //@ init_ref_readonly(p, 1/2);
    let r = peek(x);
    //@ end_ref_readonly(p);
    //@ close [f]u8_full_borrow_content(t, x)();
    //@ close_frac_borrow(f, u8_full_borrow_content(t, x));
    r
}

// Without a precreated reference, the reborrow rule is used, as before: a share of x does not give ref_initialized(x).
unsafe fn no_precreate<'b>(x: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ open u8_share('b, t, x);
    //@ let f = open_frac_borrow('b, u8_full_borrow_content(t, x), q);
    //@ open u8_full_borrow_content(t, x)();
    let r = peek(&*x); //~should_fail
    //@ close [f]u8_full_borrow_content(t, x)();
    //@ close_frac_borrow(f, u8_full_borrow_content(t, x));
    r
}

// UNSOUND if accepted: a precreated reference that is not initialized. create_ref needs ref_initialized of it.
unsafe fn precreated_only<'b>(x: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ let p = precreate_ref(x);
    let r = peek(&*x); //~should_fail
    r
}

// UNSOUND if accepted: a reference that was initialized and then ended. Its ref_initialized is gone.
unsafe fn ended_first<'b>(x: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ open u8_share('b, t, x);
    //@ let f = open_frac_borrow('b, u8_full_borrow_content(t, x), q);
    //@ open u8_full_borrow_content(t, x)();
    //@ let p = precreate_ref(x);
    //@ init_ref_readonly(p, 1/2);
    //@ end_ref_readonly(p);
    let r = peek(&*x); //~should_fail
    r
}

// A reference precreated for another place does not count: the reborrow rule is used for x.
unsafe fn other_place<'b>(x: &'b u8, y: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x)) &*& [_](<u8>.share('b, t, y));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ open u8_share('b, t, y);
    //@ let f = open_frac_borrow('b, u8_full_borrow_content(t, y), q);
    //@ open u8_full_borrow_content(t, y)();
    //@ let p = precreate_ref(y);
    //@ init_ref_readonly(p, 1/2);
    let r = peek(&*x); //~should_fail
    r
}

// One precreated reference is used up by one reborrow: a second reborrow of the same place falls back to the reborrow
// rule.
unsafe fn twice<'b>(x: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ open u8_share('b, t, x);
    //@ let f = open_frac_borrow('b, u8_full_borrow_content(t, x), q);
    //@ open u8_full_borrow_content(t, x)();
    //@ let p = precreate_ref(x);
    //@ init_ref_readonly(p, 1/2);
    let r1 = peek(&*x);
    let r2 = peek(&*x); //~should_fail
    r1
}

unsafe fn read_as<U: Copy, T: Copy>(q: *mut U) -> T
//@ req *(q as *T) |-> ?v;
//@ ens *(q as *T) |-> v &*& result == v;
{
    *(q as *mut T)
}

// UNSOUND if accepted (G339's shape): p is the address of s, whose block has ended. VeriFast keeps s's memory (G247), so
// the proof can initialize a reference from it; Miri reports undefined behaviour. So only a parameter gets create_ref.
unsafe fn dead_local() -> u8
//@ req true;
//@ ens true;
{
    let p;
    {
        let s = 7u8;
        let mut k = &s;
        p = read_as::<&u8, &u8>(&raw mut k);
    }
    //@ let q = precreate_ref(p);
    //@ init_ref_readonly(q, 1/2);
    let r = peek(&*p); //~should_fail
    r
}

// A local copy of a parameter is a local: create_ref_shared is used, which asks for a share of the place for a living
// lifetime. Here the share was opened and all of the token is in the open borrow, so it is refused.
unsafe fn local_copy<'b>(x: &'b u8) -> u8
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<u8>.share('b, t, x));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    let y = x;
    //@ open u8_share('b, t, x);
    //@ let f = open_frac_borrow('b, u8_full_borrow_content(t, x), q);
    //@ open u8_full_borrow_content(t, x)();
    //@ let p = precreate_ref(y);
    //@ init_ref_readonly(p, 1/2);
    let r = peek(&*y); //~should_fail
    r
}

struct S {
    c: Cell<u8>,
}

unsafe fn peek_s<'a>(s: &'a S)
//@ req true;
//@ ens true;
{
}

// A struct with an UnsafeCell keeps the reborrow rule (G258), even with a precreated reference.
unsafe fn cell_struct<'b>(s: &'b S)
//@ req thread_token(?t) &*& [?q]lifetime_token('b) &*& [_](<S>.share('b, t, s));
//@ ens thread_token(t) &*& [q]lifetime_token('b);
{
    //@ let p = precreate_ref(s);
    peek_s(&*s); //~should_fail
    //@ leak ref_precreated_token(s, p) &*& ref_init_perm(p, s);
}

fn main() {}
