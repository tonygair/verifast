// Specs of a trait's default method bodies may use the trait's generic parameters (here `'a`) and `Self`, and
// a required function of a trait with lifetime parameters gets a generated contract (its elided `&mut self`
// lifetime is named as in its parameter types).

pub enum Step { Match(usize), Reject(usize), Done }

pub unsafe trait Searcher<'a> {
    fn haystack(&self) -> &'a str;

    fn next(&mut self) -> Step;

    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <Self>.own(t, s0) &*& result == 0;
    {
        0
    }

    fn keep_wrong(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <Self>.own(t, s0) &*& result == 1; //~should_fail
    {
        0
    }
}

fn main() {}
