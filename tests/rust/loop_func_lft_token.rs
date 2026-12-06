// Run with -ignore_unwind_paths -skip_specless_fns. A loop whose invariant does not mention the function lifetime
// claims the fn body's function lifetime token at the fraction it has at the loop head, like a temporary, so that a
// call in the loop body can instantiate an erased elided lifetime (here that of `&mut self` in `self.next()`) with the
// function lifetime, as it can outside loops.

pub unsafe trait Searcher<'a> {
    fn next(&mut self) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1);

    fn next_nonzero(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
    {
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s);
            let n = self.next();
            if n != 0 { return n; }
        }
    }
}

// The function lifetime token does not stand in for the token of the trait's lifetime parameter: the invariant
// below drops it, and the call fails.
pub unsafe trait Searcher2<'a> {
    fn next(&mut self) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1);

    fn next_nonzero(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
    {
        loop {
            //@ inv thread_token(t) &*& *self |-> ?s &*& <Self>.own(t, s);
            let n = self.next(); //~should_fail
            if n != 0 { return n; }
        }
    }
}

fn main() {}
