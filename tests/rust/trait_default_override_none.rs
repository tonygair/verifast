// An impl fn that overrides a trait's default method without an explicit spec is checked against the contract it
// inherits from the trait, through its generated contract, which does not establish the trait's postcondition.

pub unsafe trait Searcher<'a> {
    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <Self>.own(t, s0) &*& result == 0; //~should_fail
    {
        0
    }
}

pub struct X { x: usize }

unsafe impl<'a> Searcher<'a> for X {
    fn keep(&mut self) -> usize {
        1
    }
}

fn main() {}
