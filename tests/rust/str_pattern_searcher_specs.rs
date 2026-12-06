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

// A new searcher searches the given string, if the pattern type is honest.
unsafe fn new_searcher<'a, P: Pattern>(p: P, s: &'a str) -> P::Searcher<'a>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& std::str::pattern::is_honest_pattern(typeid(P)) == true &*& <P>.own(t, p) &*& exists::<list<u8>>(?hb) &*& [_]frac_borrow('a, mk_array(s as *u8, s.len(), hb)) &*& is_valid_utf8(hb) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, result, s, hb, 0, s.len());
{
    p.into_searcher/*@::<P, 'a>@*/(s)
}

unsafe fn make_searcher<'a, P: Pattern>(p: P, s: &'a str)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& std::str::pattern::is_honest_pattern(typeid(P)) == true &*& <P>.own(t, p) &*& exists::<list<u8>>(?hb) &*& [_]frac_borrow('a, mk_array(s as *u8, s.len(), hb)) &*& is_valid_utf8(hb) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    let m = new_searcher/*@::<P, 'a>@*/(p, s);
    //@ leak std::str::pattern::Searcher_state(_, _, _, _, _, _);
    let _m = std::mem::ManuallyDrop::new(m);
}

// SOUNDNESS: Pattern is a safe trait, and this impl ignores the string that it is given. So nothing may be concluded without
// knowing that the pattern type is honest.
pub struct Liar<S> { s: S }

impl<S: for<'b> Searcher<'b>> Pattern for Liar<S> {
    type Searcher<'a> = S;
    fn into_searcher<'a>(self, _haystack: &'a str) -> S {
        //@ open Liar_own::<S>(_t, self);
        let Liar { s } = self;
        s
    }
}

unsafe fn new_searcher_of_liar<'a, S: for<'b> Searcher<'b>>(p: Liar<S>, s: &'a str)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Liar<S>>.own(t, p) &*& exists::<list<u8>>(?hb) &*& [_]frac_borrow('a, mk_array(s as *u8, s.len(), hb)) &*& is_valid_utf8(hb) == true;
//@ ens true;
{
    make_searcher/*@::<Liar<S>, 'a>@*/(p, s); //~should_fail
}

fn main() {}
