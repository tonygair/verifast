// Must fail (suite line greps the reason): refused at the call, "Cannot prove ... is_verified_closure(W ...)". Accepted (0 errors) before the fix.
// ATTACK2 p1m (HOLE if accepted; minimal form of p1): TRUSTED `rposition` asks for no token of the lifetimes in P. A type of
// this crate implements FnMut (fn_traits). VeriFast's contract for W<'k>'s call_mut gives its body a part of 'k's token, and
// W<'k>'s own says 'k is dead, so the body proves false and writes through a dangling pointer. `dead_rposition` ends 'k and
// then hands W<'k> to rposition, which calls call_mut for the last element of a non-empty slice.
#![allow(dead_code)]
#![feature(fn_traits, unboxed_closures)]
use std::marker::PhantomData;

pub struct W<'k> { x: u8, m: PhantomData<*mut &'k u8> }

/*@
pred<'k> <W<'k>>.own(t, v) = [_]lifetime_dead_token('k);
pred False() = false;

lem lend_shared_slice<'a, T>(s: &'a [T])
    req [_](<[T]>.share)('a, ?t, s) &*& [?q]lifetime_token('a);
    ens std::slice::slice_alive::<T>(s as *T, s.len(), std::slice::SliceShared('a, t, q));
{
    close std::slice::slice_alive::<T>(s as *T, s.len(), std::slice::SliceShared('a, t, q));
}

lem return_shared_slice<T>(p: *T, n: usize)
    req std::slice::slice_alive::<T>(p, n, std::slice::SliceShared(?k, ?t, ?q));
    ens [q]lifetime_token(k);
{
    open std::slice::slice_alive::<T>(p, n, _);
}
@*/

impl<'k, 'x> FnOnce<(&'x u8,)> for W<'k> {
    type Output = bool;
    extern "rust-call" fn call_once(self, _args: (&'x u8,)) -> bool {
        //@ assert [?q]lifetime_token('k);
        //@ open W_own::<'k>(_, _);
        //@ full_borrow_fake('k, False);
        //@ open_full_borrow(q, 'k, False);
        //@ open False();
        false
    }
}

impl<'k, 'x> FnMut<(&'x u8,)> for W<'k> {
    extern "rust-call" fn call_mut(&mut self, _args: (&'x u8,)) -> bool {
        //@ assert [?q]lifetime_token('k);
        //@ open W_own::<'k>(_, _);
        //@ full_borrow_fake('k, False);
        //@ open_full_borrow(q, 'k, False);
        //@ open False();
        unsafe { *std::ptr::dangling_mut::<u8>() = 1; }
        false
    }
}

unsafe fn dead_rposition<'a, 'k>(s: &'a [u8], w: W<'k>) -> Option<usize>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, s) &*& lifetime_token('k);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ end_lifetime('k);
    //@ close W_own::<'k>(t, w);
    //@ lend_shared_slice(s);
    let mut it = s.iter/*@::<u8, 'a>@*/();
    //@ return_shared_slice(s as *u8, s.len());
    //@ std::slice::iter_own_from_share::<'a, u8>(it);
    it.rposition/*@::<'a, u8, W<'k>, 'static>@*/(w)
}

fn main() {}
