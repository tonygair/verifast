// verifast_options{ignore_unwind_paths}
#![feature(pattern)]

// Std specs for the unsafe traits `str::pattern::Searcher` and `ReverseSearcher`, for generic callers. Also: an
// associated type with its own parameters in a trait in a spec file (`type Searcher<'a>;`), whose projections are Sized.

use std::str::pattern::{Pattern, ReverseSearcher, Searcher};

// These fns are generic in the searcher, not in the pattern, with P::Searcher<'a> for S: VeriFast does not support a direct call of a trait fn for a type
// that implements the trait only because of the bound of an associated type. first_end_of_pattern shows how such a caller gets there.

// The end of the first match is a char boundary within the string.
unsafe fn first_end<'a, S: Searcher<'a>>(m: &mut S) -> usize
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, S>(t, s0, ?h, ?hb, 0, h.len());
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, S>(t, s1, h, hb, ?front, h.len()) &*& is_char_boundary(hb, result) == true;
{
    match m.next_match/*@::<S, 'a, 'a>@*/() {
        Some((_, b)) => b,
        None => 0,
    }
}

unsafe fn first_end_of_pattern<'a, P: Pattern>(m: &mut P::Searcher<'a>) -> usize
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s0, ?h, ?hb, 0, h.len());
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, s1, h, hb, ?front, h.len()) &*& is_char_boundary(hb, result) == true;
{
    first_end/*@::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher, 'a>@*/(m)
}

// Nothing says that a match is not empty.
unsafe fn first_nonempty<'a, S: Searcher<'a>>(m: &mut S) -> bool
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, S>(t, s0, ?h, ?hb, 0, h.len());
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, S>(t, s1, h, hb, _, h.len()) &*& result == true; //~should_fail
{
    match m.next_match/*@::<S, 'a, 'a>@*/() {
        Some((a, b)) => a < b,
        None => true,
    }
}

// Searching from both ends needs a double-ended searcher.
unsafe fn both_ends<'a, S: ReverseSearcher<'a>>(m: &mut S)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s0 &*& std::str::pattern::Searcher_state::<'a, S>(t, s0, ?h, ?hb, 0, h.len());
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, S>(t, s1, h, hb, _, _);
{
    let f = m.next_match/*@::<S, 'a, 'a>@*/();
    let b = m.next_match_back/*@::<S, 'a, 'a>@*/(); //~should_fail
}

// A new searcher searches the given string, if the pattern type is honest.
unsafe fn new_searcher<'a, P: Pattern>(p: P, s: &'a str) -> P::Searcher<'a>
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& std::str::pattern::is_honest_pattern(typeid(P)) == true &*& <P>.own(t, p) &*& exists::<list<u8>>(?hb) &*& [_]frac_borrow('a, mk_array(s as *u8, s.len(), hb)) &*& is_valid_utf8(hb) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& std::str::pattern::Searcher_state::<'a, <P as std::str::pattern::Pattern<'a>>::Searcher>(t, result, s, hb, 0, s.len());
{
    // Passing `s` reborrows it, which asks for its share (or its bytes) and a part of the lifetime's token.
    //@ close exists::<list<u8>>(hb);
    //@ close str_share('a, t, s);
    //@ leak str_share('a, t, s);
    p.into_searcher/*@::<P, 'a>@*/(s)
}

unsafe fn make_searcher<'a, P: Pattern>(p: P, s: &'a str)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& std::str::pattern::is_honest_pattern(typeid(P)) == true &*& <P>.own(t, p) &*& exists::<list<u8>>(?hb) &*& [_]frac_borrow('a, mk_array(s as *u8, s.len(), hb)) &*& is_valid_utf8(hb) == true;
//@ ens thread_token(t) &*& [q]lifetime_token('a);
{
    //@ close exists::<list<u8>>(hb);
    //@ close str_share('a, t, s);
    //@ leak str_share('a, t, s);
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
    //@ close exists::<list<u8>>(hb);
    //@ close str_share('a, t, s);
    //@ leak str_share('a, t, s);
    make_searcher/*@::<Liar<S>, 'a>@*/(p, s); //~should_fail
}

// SOUNDNESS: a searcher need not be Send, and haystack may touch what its thread shares, e.g. count its calls in an Rc<Cell<u32>>. So a type that only
// calls haystack must not be Send for every searcher type.
pub struct AskElsewhere<'a, S> { m: *mut S, l: std::marker::PhantomData<*mut &'a str> }

/*@

pred<'a, S> <AskElsewhere<'a, S>>.own(t, w) = *w.m |-> ?s &*& std::str::pattern::Searcher_state::<'a, S>(?t0, s, ?h, ?hb, ?front, ?back);

lem AskElsewhere_send<'a, S>(t1: thread_id_t)
    req type_interp::<S>() &*& AskElsewhere_own::<'a, S>(?t, ?w);
    ens type_interp::<S>() &*& AskElsewhere_own::<'a, S>(t1, w);
{
    open AskElsewhere_own::<'a, S>(t, w);
    close AskElsewhere_own::<'a, S>(t1, w);
}

@*/

unsafe impl<'a, S> Send for AskElsewhere<'a, S> {}

impl<'a, S: Searcher<'a>> AskElsewhere<'a, S> {
    pub fn ask(self) {
        //@ open AskElsewhere_own::<'a, S>(_t, self);
        let m = self.m;
        unsafe {
            //@ std::str::pattern::share_Searcher::<'a, S>(m);
            //@ let r = precreate_ref(m);
            //@ std::str::pattern::init_ref_Searcher::<'a, S>(r);
            let _h = Searcher::haystack/*@::<S, 'a, 'a>@*/(&*m); //~should_fail
            //@ std::str::pattern::end_ref_Searcher::<'a, S>(r);
            //@ std::str::pattern::unshare_Searcher::<'a, S>(m);
            //@ leak *m |-> _ &*& std::str::pattern::Searcher_state::<'a, S>(_, _, _, _, _, _);
        }
    }
}

// On the thread that owns the searcher it is fine.
unsafe fn ask_here<'a, S: Searcher<'a>>(m: *mut S) -> &'a str
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s &*& std::str::pattern::Searcher_state::<'a, S>(t, s, ?h, ?hb, ?front, ?back);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, S>(t, s1, h, hb, front, back) &*& result == h;
{
    //@ std::str::pattern::share_Searcher::<'a, S>(m);
    //@ let r = precreate_ref(m);
    //@ std::str::pattern::init_ref_Searcher::<'a, S>(r);
    let string = Searcher::haystack/*@::<S, 'a, 'a>@*/(&*m);
    //@ std::str::pattern::end_ref_Searcher::<'a, S>(r);
    //@ std::str::pattern::unshare_Searcher::<'a, S>(m);
    string
}

// SOUNDNESS: haystack can read the string, so not after the string's lifetime.
unsafe fn ask_late<'a, S: Searcher<'a>>(m: *mut S)
//@ req thread_token(?t) &*& *m |-> ?s &*& std::str::pattern::Searcher_state::<'a, S>(t, s, ?h, ?hb, ?front, ?back);
//@ ens thread_token(t) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, S>(t, s1, h, hb, front, back);
{
    //@ std::str::pattern::share_Searcher::<'a, S>(m);
    //@ let r = precreate_ref(m);
    //@ std::str::pattern::init_ref_Searcher::<'a, S>(r);
    let _h = Searcher::haystack/*@::<S, 'a, 'a>@*/(&*m); //~should_fail
    //@ std::str::pattern::end_ref_Searcher::<'a, S>(r);
    //@ std::str::pattern::unshare_Searcher::<'a, S>(m);
}

// SOUNDNESS: haystack takes `&self`, but it can change the searcher's value: the searcher can count its calls in a Cell of its own. Here peek's result depends
// only on the value.
//@ fix peek_value<S>(s: S) -> u32;

pub unsafe trait Peek: Sized {
    unsafe fn peek(x: *const Self) -> u32;
    //@ req [?f](*x |-> ?v);
    //@ ens [f](*x |-> v) &*& result == peek_value::<Self>(v);
    //@ on_unwind_ens false;
}

unsafe fn same_value<'a, S: Searcher<'a> + Peek>(m: *mut S)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s &*& std::str::pattern::Searcher_state::<'a, S>(t, s, ?h, ?hb, ?front, ?back);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, S>(t, s1, h, hb, front, back);
{
    let before = <S as Peek>::peek(m);
    //@ std::str::pattern::share_Searcher::<'a, S>(m);
    //@ let r = precreate_ref(m);
    //@ std::str::pattern::init_ref_Searcher::<'a, S>(r);
    let _h = Searcher::haystack/*@::<S, 'a, 'a>@*/(&*m);
    //@ std::str::pattern::end_ref_Searcher::<'a, S>(r);
    //@ std::str::pattern::unshare_Searcher::<'a, S>(m);
    let after = <S as Peek>::peek(m);
    if before != after {
        //@ assert false; //~should_fail
    }
}

// Nor can it be read while the reference is in use.
unsafe fn read_in_between<'a, S: Searcher<'a> + Peek>(m: *mut S)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *m |-> ?s &*& std::str::pattern::Searcher_state::<'a, S>(t, s, ?h, ?hb, ?front, ?back);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *m |-> ?s1 &*& std::str::pattern::Searcher_state::<'a, S>(t, s1, h, hb, front, back);
{
    //@ std::str::pattern::share_Searcher::<'a, S>(m);
    //@ let r = precreate_ref(m);
    //@ std::str::pattern::init_ref_Searcher::<'a, S>(r);
    let x = <S as Peek>::peek(m); //~should_fail
    //@ std::str::pattern::end_ref_Searcher::<'a, S>(r);
    //@ std::str::pattern::unshare_Searcher::<'a, S>(m);
}

fn main() {}
