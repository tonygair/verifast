// A ghost command in the middle of a method chain, with a binder: `recv.m() /*@ |x| S @*/ .next(..)` (Part B of
// designs/PROPOSAL_verifast_ch21_three_limits_2026-12-16.md). x is bound to the value of `recv.m()`, in S only. The tag is
// the ghost-tail identity method, so the value goes on to `.next(..)` unchanged. A binder gives no permission: the lemma
// that S calls must find its chunks in the heap.
//
// The should_fail lines are the attack plan's cases 8, 9, 11 and 12 (12c, a binder that follows no expression, is in
// ghost_tail_binder_no_expr.rs), and cases 2 and 3 with a binder in a statement scope. Case 10 (a place or a borrowed temporary as the receiver) is in ghost_tail_binder_place.rs and
// ghost_tail_binder_temp.rs.

#![allow(dead_code)]

// `s.iter()` asks for evidence that `s` is alive (std::slice::slice_alive, G338): the slice's share and a part of its
// lifetime's token (SliceShared), or a part of the read permission, lent for the call by the lemmas below (SliceRead, as in
// slice_iter_specs.rs). The evidence is given back after the call.

/*@
lem lend_elems_or_empty<T>(p: *T, n: i32)
    req [?f]p[..n] |-> ?vs;
    ens [f/2]p[..n] |-> vs &*& [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
{
    match vs { nil => {} cons(v0, vs0) => {} }
    close [f/2]std::slice::elems_or_empty::<T>(p, n, vs);
}

lem return_elems_or_empty<T>(p: *T, n: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, n, ?vs) &*& [?g]p[..n] |-> vs;
    ens [f + g]p[..n] |-> vs;
{
    open std::slice::elems_or_empty::<T>(p, n, vs);
    if n == 0 { close [f]array::<T>(p, 0, nil); }
}

lem lend_slice_alive<T>(l: *[T])
    req [?f](l as *T)[..l.len()] |-> ?vs;
    ens [f/2](l as *T)[..l.len()] |-> vs &*& std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f/2, vs));
{
    lend_elems_or_empty(l as *T, l.len());
    close std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f/2, vs));
}

lem return_slice_alive<T>(l: *[T])
    req std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(?f, ?vs)) &*& [?g](l as *T)[..l.len()] |-> vs;
    ens [f + g](l as *T)[..l.len()] |-> vs;
{
    open std::slice::slice_alive::<T>(l as *T, l.len(), std::slice::SliceRead(f, vs));
    return_elems_or_empty(l as *T, l.len());
}
@*/

unsafe fn take_iter<'a>(it: std::slice::Iter<'a, u8>)
//@ req thread_token(?t) &*& <std::slice::Iter<'a, u8>>.own(t, it);
//@ ens thread_token(t);
{
    //@ leak <std::slice::Iter<'a, u8>>.own(t, it);
}

unsafe fn nop()
//@ req true;
//@ ens true;
{
}

// ---- Should pass ----

// The shape of Ch21's byteset_create: the iterator made by `iter()` is given its ownership by the proved lemma, then
// passed to `fold`.
unsafe fn fold_shared<'a>(bytes: &'a [u8]) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, bytes);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    bytes.iter/*@::<u8, 'a>@*/() /*@ |it| { open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _); std::slice::iter_own_from_share::<'a, u8>(it); } @*/
        .fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, &b| (1 << (b & 0x3f)) | a)
}

// A binder on a ghost command before `;` names the value of the statement's expression.
unsafe fn before_semi<'a>(bytes: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, bytes);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    let it = bytes.iter/*@::<u8, 'a>@*/() /*@ |i| std::slice::iter_own_from_share::<'a, u8>(i); @*/;
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    take_iter/*@::<'a>@*/(it);
}

// The binder is the value: a fact about it is a fact about the iterator that goes on.
unsafe fn binder_is_value<'a>(bytes: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, bytes);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    let it = bytes.iter/*@::<u8, 'a>@*/() /*@ |i| assert i.as_slice() == bytes; @*/;
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    //@ assert it.as_slice() == bytes;
    //@ std::slice::iter_own_from_share::<'a, u8>(it);
    take_iter/*@::<'a>@*/(it);
}

// Without a binder, a mid-chain ghost command is a plain ghost command; with one, on a value of a local type.
pub struct W(u8);

impl W {
    unsafe fn get(self) -> u8
    //@ req true;
    //@ ens result == self.0;
    {
        self.0
    }
}

unsafe fn mkw(x: u8) -> W
//@ req true;
//@ ens result.0 == x;
{
    W(x)
}

unsafe fn no_binder() -> u8
//@ req true;
//@ ens result == 4;
{
    mkw(4) /*@ assert true; @*/ .get()
}

unsafe fn binder_local_type() -> u8
//@ req true;
//@ ens result == 4;
{
    mkw(4) /*@ |w| assert w.0 == 4; @*/ .get()
}

// A chain with two binders.
unsafe fn two_binders() -> u8
//@ req true;
//@ ens result == 6;
{
    mkw(mkw(6) /*@ |v| assert v.0 == 6; @*/ .get()) /*@ |w| assert w.0 == 6; @*/ .get()
}

// ---- Should fail (attack plan, Part B) ----

// 8. No share of the slice in the heap: the lemma's precondition is not met. (Since G338, `bytes.iter()` needs evidence that
// `bytes` is alive; here that is a read permission, which is not a share.)
unsafe fn attack8<'a>(bytes: &'a [u8]) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [?f](bytes as *u8)[..bytes.len()] |-> ?vs;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [f](bytes as *u8)[..bytes.len()] |-> vs;
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& [f](bytes as *u8)[..bytes.len()] |-> vs;
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ lend_slice_alive(bytes);
    bytes.iter/*@::<u8, 'a>@*/() /*@ |it| { return_slice_alive(bytes); std::slice::iter_own_from_share::<'a, u8>(it); } @*/ //~should_fail
        .fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, &b| (1 << (b & 0x3f)) | a)
}

// 9. Iterator A is given its ownership; iterator B goes to fold.
unsafe fn attack9<'a>(xs: &'a [u8], ys: &'a [u8]) -> u64
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, xs) &*& [?f](ys as *u8)[..ys.len()] |-> ?vs;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [f](ys as *u8)[..ys.len()] |-> vs;
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& [f](ys as *u8)[..ys.len()] |-> vs;
{
    //@ close_closure_own::<{closure 0}>(t);
    //@ close u64_own(t, 0);
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, xs);
    //@ close std::slice::slice_alive::<u8>(xs as *u8, xs.len(), std::slice::SliceShared('a, t, q));
    let _a = xs.iter/*@::<u8, 'a>@*/() /*@ |it| std::slice::iter_own_from_share::<'a, u8>(it); @*/;
    //@ open std::slice::slice_alive::<u8>(xs as *u8, xs.len(), _);
    //@ lend_slice_alive(ys);
    ys.iter/*@::<u8, 'a>@*/().fold/*@::<'a, u8, u64, std_closure_<{closure 0}>>@*/(0, |a, &b| (1 << (b & 0x3f)) | a) //~should_fail
}

// 11. The binder is not bound in a later ghost command.
unsafe fn attack11<'a>(bytes: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, bytes);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));
    let it = bytes.iter/*@::<u8, 'a>@*/() /*@ |i| assert true; @*/;
    //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
    //@ std::slice::iter_own_from_share::<'a, u8>(i); //~should_fail
    take_iter/*@::<'a>@*/(it);
}

// 12a. Ghost code cannot write the program's variables.
unsafe fn attack12a<'a>(bytes: &'a [u8], other: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, bytes);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let mut b = bytes;
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, bytes);
    //@ close std::slice::slice_alive::<u8>(b as *u8, b.len(), std::slice::SliceShared('a, t, q));
    let it = b.iter/*@::<u8, 'a>@*/() /*@ |i| b = other; @*/; //~should_fail
    nop();
}

// 12b. Assigning to the binder changes the ghost variable, not the value: the fact is about the new ghost value, and the
// iterator that goes on is the old one.
// (Since G338, `xs.iter()` needs evidence that `xs` is alive; here a read permission, which gives no share of xs.)
unsafe fn attack12b<'a>(xs: &'a [u8], ys: &'a [u8])
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, ys) &*& [?f](xs as *u8)[..xs.len()] |-> ?vs;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [f](xs as *u8)[..xs.len()] |-> vs;
{
    //@ std::slice::elems_frac_borrowed_from_share_u8('a, t, ys);
    //@ close std::slice::slice_alive::<u8>(ys as *u8, ys.len(), std::slice::SliceShared('a, t, q));
    let other = ys.iter/*@::<u8, 'a>@*/();
    //@ open std::slice::slice_alive::<u8>(ys as *u8, ys.len(), _);
    //@ lend_slice_alive(xs);
    let it = xs.iter/*@::<u8, 'a>@*/() /*@ |i| { i = other; std::slice::iter_own_from_share::<'a, u8>(i); } @*/;
    //@ return_slice_alive(xs);
    take_iter/*@::<'a>@*/(it); //~should_fail
}


// 2 (with a binder). end_lifetime in a binder command inside a statement scope: half of the token is held back.
// (Since G338, `xs.iter()` needs evidence that `xs` is alive: here a read permission.)
unsafe fn attack2_binder(xs: &[u8])
//@ req [?f](xs as *u8)[..xs.len()] |-> ?vs;
//@ ens [f](xs as *u8)[..xs.len()] |-> vs;
{
    //@ lend_slice_alive(xs);
    //@ let k = begin_lifetime();
    nop();
    //@ let_lft 'k = k;
    let it = xs.iter/*@::<u8, 'k>@*/() /*@ |i| end_lifetime(k); @*/; //~should_fail
    nop();
}

// 3 (with a binder). The ownership of an Iter<'k, u8> made in a statement scope is dropped at its end; it cannot be
// passed on after it. (The slice is empty, so its share for k is made from nothing but a non-null pointer, and the evidence that it
// is alive, from nothing at all.)
unsafe fn attack3_binder(xs: &[u8])
//@ req thread_token(?t) &*& xs.len() == 0 &*& xs as *u8 as usize != 0;
//@ ens thread_token(t);
{
    //@ let k = begin_lifetime();
    //@ close array_share::<u8>(k, t, xs as *u8, 0);
    //@ div_rem_nonneg_unique((xs as *u8) as usize, 1, (xs as *u8) as usize, 0);
    //@ close slice_share::<u8>()(k, t, xs);
    //@ leak slice_share::<u8>()(k, t, xs);
    //@ close std::slice::elems_or_empty::<u8>(xs as *u8, 0, nil);
    //@ close std::slice::slice_alive::<u8>(xs as *u8, xs.len(), std::slice::SliceRead(1, nil));
    //@ let_lft 'k = k;
    let it = xs.iter/*@::<u8, 'k>@*/() /*@ |i| std::slice::iter_own_from_share::<'k, u8>(i); @*/;
    //@ open std::slice::slice_alive::<u8>(xs as *u8, xs.len(), _);
    //@ open std::slice::elems_or_empty::<u8>(xs as *u8, 0, nil);
    take_iter(it); //~should_fail
    //@ end_lifetime(k);
}

// The same with the ownership used inside the scope: verifies (so the case above fails for the drop, not the setup).
unsafe fn scope_binder_ok(xs: &[u8])
//@ req thread_token(?t) &*& xs.len() == 0 &*& xs as *u8 as usize != 0;
//@ ens thread_token(t);
{
    //@ let k = begin_lifetime();
    //@ close array_share::<u8>(k, t, xs as *u8, 0);
    //@ div_rem_nonneg_unique((xs as *u8) as usize, 1, (xs as *u8) as usize, 0);
    //@ close slice_share::<u8>()(k, t, xs);
    //@ leak slice_share::<u8>()(k, t, xs);
    //@ let_lft 'k = k;
    {
        //@ close std::slice::elems_or_empty::<u8>(xs as *u8, 0, nil);
        //@ close std::slice::slice_alive::<u8>(xs as *u8, xs.len(), std::slice::SliceRead(1, nil));
        let it = xs.iter/*@::<u8, 'k>@*/() /*@ |i| std::slice::iter_own_from_share::<'k, u8>(i); @*/;
        //@ open std::slice::slice_alive::<u8>(xs as *u8, xs.len(), _);
        //@ open std::slice::elems_or_empty::<u8>(xs as *u8, 0, nil);
        take_iter/*@::<'k>@*/(it);
    }
    //@ end_lifetime(k);
}

fn main() {}
