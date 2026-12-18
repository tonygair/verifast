// The own of a `&'a T` is written folded in a hand-written spec (`<&'a T>.own`, that is `Shared_ref_own::<'a, T>`) and unfolded
// in a generated contract (`[_](<T>.share('a, t, l))`). VeriFast converts between the two when a chunk of one form is wanted and
// only the other is there, as `close` and `open` would. So a safe trait impl with Self = `&'a T` can have a spec in either form:
// it is checked against the trait's contract (folded) and against its own generated contract (unfolded).

#![allow(dead_code)]

/*@

// Both directions, as ghost code would do them.

lem close_auto<'a>(t: thread_id_t, l: &'a [u8])
    req [_](<[u8]>.share('a, t, l));
    ens <&'a [u8]>.own(t, l);
{}

lem open_auto<'a>(t: thread_id_t, l: &'a [u8])
    req <&'a [u8]>.own(t, l);
    ens [_](<[u8]>.share('a, t, l)) &*& <&'a [u8]>.own(t, l);
{}

lem open_auto_pattern<'a>(t: thread_id_t, l: &'a u32)
    req <&'a u32>.own(t, l);
    ens [_](<u32>.share(?k, t, l)) &*& k == 'a;
{}

lem close_auto_dummy<'a>(t: thread_id_t, l: &'a u32)
    req [_](<u32>.share('a, t, l));
    ens [_](<&'a u32>.own(t, l));
{}

// Many conversions in one function: afterwards, the other automation rules (here the auto-close of `outer`) are still tried.
pred inner(x: i32;) = true;
pred outer(x: i32;) = inner(x);

lem many_conversions<'a>(t: thread_id_t, l: &'a u32)
    req [_](<u32>.share('a, t, l)) &*& inner(5);
    ens [_](<u32>.share('a, t, l)) &*& outer(5);
{
    assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l);
    assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l);
    assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l);
    assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l);
    assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l); assert <&'a u32>.own(t, l);
}

// The conversion does not accept more than `open`/`close` would.

lem close_wrong_thread<'a>(t: thread_id_t, t2: thread_id_t, l: &'a [u8])
    req [_](<[u8]>.share('a, t, l));
    ens <&'a [u8]>.own(t2, l); //~should_fail
{}

lem close_wrong_value<'a>(t: thread_id_t, l: &'a [u8], l2: &'a [u8])
    req [_](<[u8]>.share('a, t, l));
    ens <&'a [u8]>.own(t, l2); //~should_fail
{}

// As `close` would, only a dummy fraction of the share is used.
lem close_from_half_share<'a>(t: thread_id_t, l: &'a [u8])
    req [1/2](<[u8]>.share('a, t, l));
    ens <&'a [u8]>.own(t, l); //~should_fail
{}

lem close_wrong_lifetime<'a, 'b>(t: thread_id_t, l: &'a u32)
    req [_](<u32>.share('b, t, l));
    ens <&'a u32>.own(t, l); //~should_fail
{}

lem open_wrong_thread<'a>(t: thread_id_t, t2: thread_id_t, l: &'a u32)
    req <&'a u32>.own(t, l);
    ens [_](<u32>.share('a, t2, l)); //~should_fail
{}

lem open_wrong_lifetime<'a, 'b>(t: thread_id_t, l: &'a u32)
    req <&'a u32>.own(t, l);
    ens [_](<u32>.share('b, t, l)); //~should_fail
{}

// Only a dummy fraction of the share is given.
lem open_whole_share<'a>(t: thread_id_t, l: &'a u32)
    req <&'a u32>.own(t, l);
    ens <u32>.share('a, t, l); //~should_fail
{}

lem open_half_share<'a>(t: thread_id_t, l: &'a u32)
    req <&'a u32>.own(t, l);
    ens [1/2](<u32>.share('a, t, l)); //~should_fail
{}

// A shared reference's own does not give what a non-shared own would.
lem open_no_points_to<'a>(t: thread_id_t, l: &'a u32)
    req <&'a u32>.own(t, l);
    ens *l |-> ?v; //~should_fail
{}

lem open_no_full_borrow<'a>(t: thread_id_t, l: &'a u32)
    req <&'a u32>.own(t, l);
    ens full_borrow('a, <u32>.full_borrow_content(t, l)); //~should_fail
{}

// The own of a `&'a mut T` is not converted.
lem mut_close<'a>(t: thread_id_t, l: &'a mut u32)
    req [_](<u32>.share('a, t, l));
    ens <&'a mut u32>.own(t, l); //~should_fail
{}

lem mut_open<'a>(t: thread_id_t, l: &'a mut u32)
    req <&'a mut u32>.own(t, l);
    ens [_](<u32>.share('a, t, l)); //~should_fail
{}

@*/

trait Probe {
    fn probe(&mut self) -> bool;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
}

// Self = `&'a [T]`, spec as the trait's (folded), safe body.
impl Probe for &[u8] {
    fn probe(&mut self) -> bool
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    {
        self.len() == 0
    }
}

struct Pt {
    x: u32,
    y: u32,
}

// Self = `&'a T`, spec as the trait's (folded).
impl Probe for &Pt {
    fn probe(&mut self) -> bool
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    {
        true
    }
}

trait Probe3 {
    fn probe3(&mut self) -> bool;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
}

// Generic Self = `&'a T`.
impl<'a, T> Probe3 for &'a T {
    fn probe3(&mut self) -> bool
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    {
        false
    }
}

trait Probe2 {
    fn probe2(&mut self) -> bool;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
}

// Self = `&'a [T]`, spec unfolded, as a generated contract writes it.
impl Probe2 for &[u8] {
    fn probe2(&mut self) -> bool
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& [_](<[u8]>.share('_0, t, v0));
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& [_](<[u8]>.share('_0, t, v1));
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& [_](<[u8]>.share('_0, t, v1));
    {
        true
    }
}

// An unsafe fn has no generated contract, so only the prototype check (against the trait's folded contract) applies here.
trait Probe4 {
    unsafe fn probe4(&mut self) -> bool;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& <Self>.own(t, v0);
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& <Self>.own(t, v1);
}

// Self = `&'a [T]`, spec unfolded: follows from the trait's contract.
impl Probe4 for &[u8] {
    unsafe fn probe4(&mut self) -> bool
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& [_](<[u8]>.share('_0, t, v0));
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& [_](<[u8]>.share('_0, t, v1));
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& [_](<[u8]>.share('_0, t, v1));
    {
        true
    }
}

// Self = `&'a mut T`: its own is a full borrow, not a share, so an unfolded shared-reference spec does not follow from the trait's.
impl Probe4 for &mut Pt {
    unsafe fn probe4(&mut self) -> bool
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?v0 &*& [_](<Pt>.share('_0, t, v0)); //~should_fail
    //@ ens thread_token(t) &*& *self |-> ?v1 &*& [_](<Pt>.share('_0, t, v1));
    //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1 &*& [_](<Pt>.share('_0, t, v1));
    {
        true
    }
}

fn main() {}
