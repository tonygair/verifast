// G235, trial: -track_raw_ref_mut. `&mut E`, with E a single value reached through a raw pointer, takes the permission for E until the new reference is
// ended. VeriFast ends it itself where a local that is only used in place goes out of scope.
// Run with -track_raw_ref_mut -allow_should_fail -allow_dead_code. Not covered: slices, str, and a `&mut` made from a `&mut` or from a local.

struct Pair { a: u8, b: u8 }

// ---- Accepted

unsafe fn ok_local(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> 2;
{
    let r = &mut *p;
    *r = 2;
}

unsafe fn ok_in_turn(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> 3;
{
    {
        let a = &mut *p;
        *a = 2;
    }
    let b = &mut *p;
    *b = 3;
}

unsafe fn ok_moved(p: *mut u8) -> u8
//@ req *p |-> ?v;
//@ ens *p |-> 2 &*& result == v;
{
    let a = &mut *p;
    let b = a;
    let x = *b;
    *b = 2;
    x
}

unsafe fn ok_branch(p: *mut u8, c: bool)
//@ req *p |-> ?v;
//@ ens *p |-> ?v1;
{
    if c {
        let r = &mut *p;
        *r = 1;
    } else {
        *p = 2;
    }
}

unsafe fn ok_generic<T>(p: *mut T, x: T)
//@ req thread_token(?t) &*& *p |-> ?v &*& <T>.own(t, v) &*& <T>.own(t, x);
//@ ens thread_token(t) &*& *p |-> x &*& <T>.own(t, x);
//@ on_unwind_ens true;
{
    let r = &mut *p;
    *r = x;
}

fn set(r: &mut u8)
//@ req *r |-> ?v;
//@ ens *r |-> 5;
//@ on_unwind_ens false;
{
    *r = 5;
}

// Passed to a call: the proof ends it.
unsafe fn ok_passed(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> 5;
{
    set(&mut *p);
    //@ end_ref_mut_::<u8>();
}

// Handed out: the caller gets the token.
unsafe fn ok_returned<'a>(p: *mut u8) -> &'a mut u8
//@ req *p |-> ?v;
//@ ens *(result as *u8) |-> v &*& ref_mut_end_token::<u8>(result as *u8, p);
{
    &mut *p
}

unsafe fn ok_caller(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> 7;
{
    let r = ok_returned(p);
    *r = 7;
    //@ end_ref_mut(r as *u8);
}

// ---- Refused

// The proofs above aren't empty.
unsafe fn bad_false(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
{
    {
        let r = &mut *p;
        *r = 2;
    }
    *p = 3;
    //@ assert false; //~should_fail
}

// null_ref, and d3 for a single value: no memory
unsafe fn bad_null(p: *mut u8)
//@ req true;
//@ ens true;
{
    let _o: Option<&mut u8> = Some(&mut *p); //~should_fail
}

// a13: two at once
unsafe fn bad_two(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
{
    let a = &mut *p;
    let b = &mut *p; //~should_fail
    *a = 1;
    *b = 2;
}

// k9 for a single value: the older pointer is written, then the reference is used
unsafe fn bad_old_write(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
{
    let a = &mut *p;
    *p = 2; //~should_fail
    *a = 3;
}

// r3 for a single value: the older pointer is read
unsafe fn bad_old_read(p: *mut u8) -> u8
//@ req *p |-> ?v;
//@ ens true;
{
    let a = &mut *p;
    let x = *p; //~should_fail
    *a = 3;
    x
}

unsafe fn bad_after_end(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
{
    let a = &mut *p;
    //@ end_ref_mut(a as *u8);
    *p = 2;
    *a = 3; //~should_fail
}

// The reference outlives its variable as a raw pointer, so VeriFast must not end it there.
unsafe fn bad_kept_raw(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
{
    let q: *mut u8;
    {
        let a = &mut *p;
        q = a as *mut u8;
    }
    *p = 1; //~should_fail
    *q = 2;
}

// The same, and the raw pointer was made while the variable was used in place too
unsafe fn bad_kept_raw_after_use(p: *mut u8)
//@ req *p |-> ?v;
//@ ens true;
{
    let q: *mut u8;
    {
        let a = &mut *p;
        *a = 1;
        q = &raw mut *a;
        *q = 2;
    }
    *p = 3; //~should_fail
    *q = 4;
}

// A shared reference is in use
unsafe fn bad_beside_reader(p: *mut u8) -> u8
//@ req *p |-> ?v;
//@ ens true;
{
    //@ let t0 = precreate_ref(p);
    //@ init_ref_readonly(t0, 1/2);
    let t: &u8 = &*p;
    let r = &mut *p; //~should_fail
    *r = 1;
    *t
}

// The whole and a part
unsafe fn bad_whole_and_field(p: *mut Pair)
//@ req *p |-> ?v &*& pointer_within_limits(&(*p).a) == true;
//@ ens true;
{
    let w = &mut *p;
    let f = &mut (*p).a; //~should_fail
    *f = 1;
    (*w).b = 2;
}

// ---- A `&mut` that is itself behind a raw pointer (found in the review of the first version, round51-g235). The borrow checker does not follow h.

struct Wrap<'a> { r: &'a mut u8 }
struct Deep<'a> { w: Wrap<'a> }
struct Gen<'a, T> { r: &'a mut T }

unsafe fn ok_nested_turn<'a>(h: *mut Wrap<'a>)
//@ req (*h).r |-> ?r &*& *r |-> ?v;
//@ ens (*h).r |-> r &*& *r |-> 2;
{
    {
        let a = &mut *(*h).r;
        *a = 1;
    }
    let b = &mut *(*h).r;
    *b = 2;
}

unsafe fn ok_kept_turn(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> 3;
{
    let mut w = Wrap { r: &mut *p };
    let h = &raw mut w;
    {
        let b = &mut *(*h).r;
        *b = 2;
    }
    {
        let a = &mut *(*h).r;
        *a = 3;
    }
    //@ end_ref_mut_::<u8>();
}

unsafe fn bad_nested_two<'a>(h: *mut Wrap<'a>)
//@ req (*h).r |-> ?r &*& *r |-> ?v;
//@ ens (*h).r |-> r &*& *r |-> 3;
{
    let a = &mut *(*h).r;
    let b = &mut *(*h).r; //~should_fail
    *b = 2;
    *a = 3;
}

unsafe fn bad_nested_old_write<'a>(h: *mut Wrap<'a>)
//@ req (*h).r |-> ?r &*& *r |-> ?v;
//@ ens (*h).r |-> r &*& *r |-> 3;
{
    let a = &mut *(*h).r;
    *(*h).r = 2; //~should_fail
    *a = 3;
}

unsafe fn bad_nested_none<'a>(h: *mut Wrap<'a>)
//@ req (*h).r |-> ?r;
//@ ens (*h).r |-> r;
{
    let _o: Option<&mut u8> = Some(&mut *(*h).r); //~should_fail
}

unsafe fn bad_deep_two<'a>(h: *mut Deep<'a>)
//@ req (*h).w.r |-> ?r &*& *r |-> ?v;
//@ ens (*h).w.r |-> r &*& *r |-> 3;
{
    let a = &mut *(*h).w.r;
    let b = &mut *(*h).w.r; //~should_fail
    *b = 2;
    *a = 3;
}

unsafe fn bad_generic_two<'a, T>(h: *mut Gen<'a, T>)
//@ req (*h).r |-> ?r &*& *r |-> ?v;
//@ ens (*h).r |-> r &*& *r |-> v;
{
    let _a: Option<&mut T> = Some(&mut *(*h).r);
    let _b: Option<&mut T> = Some(&mut *(*h).r); //~should_fail
}

unsafe fn bad_kept_two(p: *mut u8)
//@ req *p |-> ?v;
//@ ens *p |-> 3;
{
    let mut w = &mut *p;
    let h = &raw mut w;
    let a = &mut **h;
    let b = &mut **h; //~should_fail
    *b = 2;
    *a = 3;
}

fn main() {
    unsafe {
        let mut x = 0u8;
        let mut w = Wrap { r: &mut x };
        ok_nested_turn(&raw mut w);
    }
}
