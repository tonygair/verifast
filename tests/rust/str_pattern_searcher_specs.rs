// verifast_options{ignore_unwind_paths}
#![feature(pattern)]

// Std specs for the unsafe traits `str::pattern::Searcher` and `ReverseSearcher`, for generic callers. Also: an
// associated type with its own parameters in a trait in a spec file (`type Searcher<'a>;`), whose projections are Sized.

use std::str::pattern::{Pattern, ReverseSearcher, Searcher};

// The end of the first match is a char boundary within the string.
unsafe fn first_end<'a, P: Pattern>(m: &mut P::Searcher<'a>) -> usize
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s0, ?h, ?hb, 0, h.len());
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s1, h, hb, ?front, h.len()) &*& is_char_boundary(hb, result) == true;
{
    match m.next_match/*@::< <P as std::str::pattern::Pattern<'a>>::Searcher, 'a, 'a>@*/() {
        Some((_, b)) => b,
        None => 0,
    }
}

// Nothing says that a match is not empty.
unsafe fn first_nonempty<'a, P: Pattern>(m: &mut P::Searcher<'a>) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s0, ?h, ?hb, 0, h.len());
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s1, h, hb, _, h.len()) &*& result == true; //~should_fail
{
    match m.next_match/*@::< <P as std::str::pattern::Pattern<'a>>::Searcher, 'a, 'a>@*/() {
        Some((a, b)) => a < b,
        None => true,
    }
}

// Searching from both ends needs a double-ended searcher.
unsafe fn both_ends<'a, P: Pattern<Searcher<'a>: ReverseSearcher<'a>>>(m: &mut P::Searcher<'a>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s0, ?h, ?hb, 0, h.len());
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s1, h, hb, _, _);
{
    let f = m.next_match/*@::< <P as std::str::pattern::Pattern<'a>>::Searcher, 'a, 'a>@*/();
    let b = m.next_match_back/*@::< <P as std::str::pattern::Pattern<'a>>::Searcher, 'a, 'a>@*/(); //~should_fail
}

fn main() {}
