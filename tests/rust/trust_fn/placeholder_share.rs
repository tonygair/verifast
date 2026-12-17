// P has an .own, but no .share, so it gets the placeholder .share = true: anyone can claim that any address is a shared P. A trusted fn
// that makes a P from a &P then gives the ownership of memory that is not there.
pub struct P { p: *mut u8 }

/*@
pred <P>.own(t, v) = *v.p |-> ?_;

lem P_send(t1: thread_id_t)
    req <P>.own(?t0, ?v);
    ens <P>.own(t1, v);
{
    open <P>.own(t0, v);
    close <P>.own(t1, v);
}
@*/

fn copy<'a>(x: &'a P) -> P { P { p: Box::into_raw(Box::new(unsafe { *x.p })) } }

unsafe fn attack<'a>(x: &'a P)
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(x));
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close P_share('a, t, x);
    //@ leak P_share('a, t, x);
    let y = copy/*@::<'a>@*/(x);
    std::mem::forget(y);
}

fn main() {}
