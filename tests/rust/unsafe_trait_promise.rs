// The contract of a safe fn of an UNSAFE trait may promise more than the fn's type (G152): whoever writes `unsafe impl` promises to
// keep the trait's documented rules. Each impl in this crate is checked against the promise. (unsafe_trait_promise_bad.rs: what
// is refused.)

/*@
// What a step of a searcher of type Self promises: the index is within the searcher's bounds.
type_pred_decl <Self>.step_ok : pred(Self, usize);
@*/

/// # Safety
/// `next` returns an index within the searcher's bounds.
pub unsafe trait Searcher {
    fn next(&mut self) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& [_](<Self>.step_ok)(s0, result);

    // A default method relies on the promise, and passes it on.
    fn next_twice(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& [_](<Self>.step_ok)(_, result);
    {
        self.next();
        self.next()
    }
}

pub struct Ten { x: u8 }

/*@
pred <Ten>.own(t, s) = true;
pred ten_step(s: Ten, i: usize) = i < 10;
type_pred_def <Ten>.step_ok = ten_step;
@*/

unsafe impl Searcher for Ten {
    fn next(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?s0 &*& <Ten>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Ten>.own(t, s1) &*& [_]ten_step(s0, result);
    {
        //@ close ten_step(s0, 3);
        //@ leak ten_step(s0, 3);
        3
    }
}

pub unsafe trait Small {
    fn small() -> usize;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result < 10;
}

pub enum E {}

unsafe impl Small for E {
    fn small() -> usize
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& result == 7;
    { 7 }
}

// Verified code relies on the promise.
unsafe fn use_small<T: Small>(p: *const u8) -> u8
//@ req thread_token(currentThread) &*& p[..10] |-> ?bs;
//@ ens thread_token(currentThread) &*& p[..10] |-> bs;
{
    let i = T::small();
    //@ array_split(p, i);
    //@ open array(p + i, 10 - i, _);
    let b = *p.add(i);
    //@ close array(p + i, 10 - i, _);
    //@ array_join(p);
    b
}

fn main() {}
