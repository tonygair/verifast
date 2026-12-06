// verifast_options{ignore_unwind_paths}

// `str::Chars` (and `str::CharIndices`, where the prelude declares it) have no drop glue, so a struct whose
// other fields are trivially droppable needs no `_drop` lemma when it has a user-defined `.own`.

pub struct Searcher<'a> {
    chars: core::str::Chars<'a>,
    count: usize,
}

/*@

pred<'a> <Searcher<'a>>.own(t, s) = true;

lem Searcher_own_mono<'a0, 'a1>()
    req Searcher_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Searcher_own::<'a1>(t, Searcher::<'a1> { chars: upcast(v.chars), count: upcast(v.count) });
{
    open Searcher_own::<'a0>(t, v);
    close Searcher_own::<'a1>(t, Searcher::<'a1> { chars: upcast(v.chars), count: upcast(v.count) });
}

@*/

impl<'a> Searcher<'a> {
    pub fn count(&mut self) -> usize
    //@ req thread_token(?t) &*& *self |-> ?s0 &*& <Searcher<'a>>.own(t, s0);
    //@ ens thread_token(t) &*& *self |-> s0 &*& <Searcher<'a>>.own(t, s0) &*& result == s0.count;
    {
        self.count
    }
}

fn main() {}
