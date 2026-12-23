// A call of `ExactSizeIterator::len` for a struct of this crate whose impl does not write `len` runs the trait's provided body,
// `let (lower, upper) = self.size_hint(); assert_eq!(upper, Some(lower)); lower`. VeriFast reads that body in core's MIR
// (vf_mir_exporter/src/provided_len.rs) and verifies the call as the call of the struct's own size_hint, with a proof that
// `r.1 == Some(r.0)` for its result r, and the result r.0. Nothing about len is taken on trust. Lines marked should_fail must be refused.
#![allow(dead_code)]

// Three elements, always.
struct Three;

impl Iterator for Three {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }

    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req thread_token(?t) &*& [_](<Three>.share)(?k, t, self) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& result.0 == 3 &*& result.1 == std::option::Option::Some(3);
    //@ on_unwind_ens false;
    {
        //@ close usize_own(t, 3);
        //@ close usize_own(t, 3);
        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(3));
        let r = (3, Some(3));
        //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
        r
    }
}

impl ExactSizeIterator for Three {}

// Positive: len is size_hint's first value.
fn three_len<'a>(x: &'a Three) -> usize
//@ req thread_token(?t) &*& [_](<Three>.share)('a, t, x) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == 3;
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let n = ExactSizeIterator::len(x);
    //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
    n
}

// Must fail: the result is 3, not something else.
fn three_len_wrong<'a>(x: &'a Three) -> usize
//@ req thread_token(?t) &*& [_](<Three>.share)('a, t, x) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == 3;
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let n = ExactSizeIterator::len(x);
    //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
    //@ assert n == 4; //~should_fail
    n
}

// A size_hint whose bounds can differ: then len's assertion can fail, and VeriFast must prove that it does not.
struct Loose;

impl Iterator for Loose {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }

    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req thread_token(?t) &*& [_](<Loose>.share)(?k, t, self) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& result.0 == 1;
    //@ on_unwind_ens false;
    {
        //@ close usize_own(t, 1);
        //@ close <std::option::Option<usize>>.own(t, std::option::Option::None);
        let r = (1, None);
        //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
        r
    }
}

impl ExactSizeIterator for Loose {}

// Must fail: Loose's size_hint does not promise `r.1 == Some(r.0)`, so len may panic, and this call is refused.
fn loose_len<'a>(x: &'a Loose) -> usize
//@ req thread_token(?t) &*& [_](<Loose>.share)('a, t, x) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == 1;
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let n = ExactSizeIterator::len(x); //~should_fail
    //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
    n
}

// A struct that writes its own len, which disagrees with its size_hint (safe, and allowed). Its calls are not replaced: they call
// its own len, with its own contract. And Three's len is unaffected by it.
struct Liar;

impl Iterator for Liar {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }

    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req thread_token(?t) &*& [_](<Liar>.share)(?k, t, self) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& result.0 == 0 &*& result.1 == std::option::Option::Some(0);
    //@ on_unwind_ens false;
    {
        //@ close usize_own(t, 0);
        //@ close usize_own(t, 0);
        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(0));
        let r = (0, Some(0));
        //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
        r
    }
}

impl ExactSizeIterator for Liar {
    fn len(&self) -> usize
    //@ req thread_token(?t) &*& [_](<Liar>.share)(?k, t, self) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == 7;
    //@ on_unwind_ens false;
    { 7 }
}

// Positive: Liar's len is its own fn.
fn liar_len<'a>(x: &'a Liar) -> usize
//@ req thread_token(?t) &*& [_](<Liar>.share)('a, t, x) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == 7;
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    ExactSizeIterator::len(x)
}

// Must fail: it is not size_hint's first value.
fn liar_len_is_not_size_hint<'a>(x: &'a Liar) -> usize
//@ req thread_token(?t) &*& [_](<Liar>.share)('a, t, x) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let n = ExactSizeIterator::len(x);
    //@ assert n == 0; //~should_fail
    n
}

// Positive, after Liar: Three's len is still size_hint's first value.
fn three_len_again<'a>(x: &'a Three) -> usize
//@ req thread_token(?t) &*& [_](<Three>.share)('a, t, x) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == 3;
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let n = ExactSizeIterator::len(x);
    //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
    n
}

// Positive: `x.len()` for `x: &mut Three` calls core's impl for `&mut I`, whose len is `(**self).len()`: Three's provided len, given
// `&**self`.
unsafe fn three_len_mut<'a>(x: &'a mut Three) -> usize
//@ req thread_token(?t) &*& [_](<Three>.share)(?k, t, x) &*& [?q]lifetime_token(k);
//@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result == 3;
{
    let n = x.len();
    //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
    n
}

// Must fail: the same for Loose, whose size_hint does not promise `r.1 == Some(r.0)`.
unsafe fn loose_len_mut<'a>(x: &'a mut Loose) -> usize
//@ req thread_token(?t) &*& [_](<Loose>.share)(?k, t, x) &*& [?q]lifetime_token(k);
//@ ens thread_token(t) &*& [q]lifetime_token(k);
{
    let n = x.len(); //~should_fail
    //@ leak <(usize, std::option::Option<usize>)>.own(t, _);
    n
}

// Must fail: through `&mut`, Liar's call is not replaced either (its impl has its own len), and VeriFast has no contract for core's
// impl for `&mut I`, so the call is refused.
unsafe fn liar_len_mut<'a>(x: &'a mut Liar) -> usize
//@ req thread_token(?t) &*& [_](<Liar>.share)(?k, t, x) &*& [?q]lifetime_token(k);
//@ ens thread_token(t) &*& [q]lifetime_token(k);
{
    x.len() //~should_fail
}

// Must fail: for a type parameter, the call can run any impl's len (a safe impl in another crate can return anything), so it
// is not replaced. VeriFast has no contract for the trait fn itself, so the call is refused.
fn generic_len<'a, I: ExactSizeIterator>(x: &'a I) -> usize
//@ req thread_token(?t) &*& [_](<I>.share)('a, t, x) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    ExactSizeIterator::len(x) //~should_fail
}

fn main() {}
