// Run with -skip_specless_fns. A safe required trait fn with an explicit spec stays declared under -skip_specless_fns, so a default body can
// call it. An impl fn without its own spec is skipped like any specless fn (and reported); an impl fn with an
// explicit spec is checked against the contract it inherits from the trait fn. The explicit spec cannot name the
// elided lifetime of `&mut self`; like a generated contract, it requires and gives back a fraction of its token.

pub unsafe trait Searcher<'a> {
    fn next(&mut self) -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1);

    fn next_twice(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
    {
        // For now the call's erased trait lifetime 'a stays 'static (a trait-level lifetime parameter is not
        // instantiated with a held lifetime; see erased_lifetime_trait_param.rs), so the call fails.
        self.next(); //~should_fail
        self.next()
    }

    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <Self>.own(t, s0) &*& result == 0;
    {
        0
    }
}

pub struct A { x: usize }

// No explicit specs: skipped (listed as skipped impls of specified trait fns), although `keep` would not
// establish the trait's postcondition.
unsafe impl<'a> Searcher<'a> for A {
    fn next(&mut self) -> usize { 1 }
    fn keep(&mut self) -> usize { 1 }
}

pub struct B { x: usize }

// Explicit specs: checked against the inherited contracts.
unsafe impl<'a> Searcher<'a> for B {
    fn next(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <B>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <B>.own(t, s1);
    { 0 }

    fn keep(&mut self) -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <B>.own(t, s0);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> s0 &*& <B>.own(t, s0) &*& result == 0;
    { 0 }
}

fn main() {}
