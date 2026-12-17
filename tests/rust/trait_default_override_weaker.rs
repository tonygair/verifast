// An override whose explicit spec is weaker than the contract it inherits from the trait's default method is
// rejected: its spec must imply the inherited contract.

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
    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <X>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <X>.own(t, s0);
    {
        1
    }
}

fn main() {}
