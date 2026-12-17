// Names in the spec of a trait's required fn are resolved relative to the trait's module and its (ghost) imports,
// as in the trait's default bodies: here `<Step>` names pat::Step and `<Done>` names other::Done.

mod other {
    pub struct Done { pub n: i32 }
}

mod pat {
    //@ use other::Done;

    pub enum Step { A, B }

    pub unsafe trait Searcher {
        unsafe fn next(x: i32) -> Step;
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <Step>.own(t, result);

        unsafe fn finish(x: i32) -> super::other::Done;
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <Done>.own(t, result);

        unsafe fn next2(x: i32) -> Step
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <Step>.own(t, result);
        {
            Self::next(x)
        }
    }

    pub unsafe trait Bad {
        // A name that is not in scope in the trait's module is still rejected.
        unsafe fn bad(x: i32) -> i32;
        //@ req thread_token(?t);
        //@ ens thread_token(t) &*& <NoSuchType>.own(t, result); //~should_fail
    }
}

fn main() {}
