// Run with -skip_specless_fns. Library fns that have a contract call these skipped impls of trait fns that have none, so VeriFast must list them
// (G381): "8 impls of library trait fns skipped", and "1 derived impls of library trait fns skipped".
#![allow(dead_code)]
#![feature(pattern)]
use std::alloc::{GlobalAlloc, Layout};
use std::fmt::{Debug, Display, Formatter, LowerHex};
use std::str::pattern::{ReverseSearcher, SearchStep, Searcher};

// On an Err, Result::unwrap and Result::expect call this.
pub struct Bad { n: u32 }
impl Debug for Bad {
    fn fmt(&self, _: &mut Formatter<'_>) -> std::fmt::Result { unsafe { std::hint::assert_unchecked(self.n == 7) }; Ok(()) }
}

// Only counted: it calls the impl for Bad, which is listed.
#[derive(Debug)]
pub struct Outer { bad: Bad }

// Listed: the attribute alone does not make it a derived impl.
pub struct Marked;
#[automatically_derived]
impl Debug for Marked {
    fn fmt(&self, _: &mut Formatter<'_>) -> std::fmt::Result { unsafe { std::hint::assert_unchecked(false) }; Ok(()) }
}

// panic_fmt calls these, if its arguments have a Bad in them.
impl Display for Bad {
    fn fmt(&self, _: &mut Formatter<'_>) -> std::fmt::Result { unsafe { std::hint::assert_unchecked(self.n == 7) }; Ok(()) }
}
impl LowerHex for Bad {
    fn fmt(&self, _: &mut Formatter<'_>) -> std::fmt::Result { unsafe { std::hint::assert_unchecked(self.n == 7) }; Ok(()) }
}

// The default next_match and next_match_back call `next` and `next_back`. (`haystack` is in the list of impls of specified trait fns.)
pub struct Search<'a>(&'a str);
unsafe impl<'a> Searcher<'a> for Search<'a> {
    fn haystack(&self) -> &'a str { self.0 }
    fn next(&mut self) -> SearchStep { SearchStep::Match(0, 1000) }
}
unsafe impl<'a> ReverseSearcher<'a> for Search<'a> {
    fn next_back(&mut self) -> SearchStep { SearchStep::Match(0, 1000) }
}

// std::alloc::alloc calls this.
pub struct Alloc;
unsafe impl GlobalAlloc for Alloc {
    unsafe fn alloc(&self, _: Layout) -> *mut u8 { 8 as *mut u8 }
    unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
}
#[global_allocator]
static ALLOC: Alloc = Alloc;

// Not listed: no library fn with a contract calls it. (This was `impl PartialEq for Bad` until PartialEq::eq got a contract (Ch28 D1):
// generic code can now call that impl through the contract, so it is listed.)
impl std::ops::Not for Bad {
    type Output = u32;
    fn not(self) -> u32 { 0 }
}

unsafe fn unwrap(b: Bad) -> u32
//@ req thread_token(?t) &*& <Bad>.own(t, b);
//@ ens thread_token(t);
{
    let r: Result<u32, Bad> = Err(b);
    r.unwrap()
}

fn main() {}
