#![feature(slice_internals)]
// Std specs used by core::str::pattern's StrSearcher: `str::{is_empty, as_bytes, ceil_char_boundary,
// floor_char_boundary}`, `str` range indexing, `Chars::next_back`, `slice::memchr::{memchr, memrchr}`,
// `(a..b).rev()` and `Rev`, `cmp::min`, `[u8] == [u8]`, and the `str::CharIndices` struct.

use std::cmp;

struct S<'a> {
    it: std::str::CharIndices<'a>,
}

fn empty<'a>(s: &'a str) -> bool
//@ req [?q]lifetime_token('a) &*& [_](<str>.share)('a, ?t, s);
//@ ens [q]lifetime_token('a) &*& result == (s.len() == 0);
{
    //@ open str_share('a, t, s);
    //@ open exists(?bs);
    //@ let qb = open_frac_borrow('a, mk_array(s as *u8, s.len(), bs), q);
    //@ open [qb]mk_array::<u8>(s as *u8, s.len(), bs)();
    let r = s.is_empty();
    //@ close [qb]mk_array::<u8>(s as *u8, s.len(), bs)();
    //@ close_frac_borrow(qb, mk_array(s as *u8, s.len(), bs));
    r
}

// `s.as_bytes()` reborrows s, which asks for evidence that the bytes are there.
unsafe fn bytes(s: &str) -> *const u8
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s as *u8;
{
    s.as_bytes() as *const [u8] as *const u8
}

// `s.as_bytes().len()` reborrows s and the slice it returns, which asks for evidence that the bytes are there.
unsafe fn bytes_len(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len();
{
    s.as_bytes().len()
}

// The ceil/floor specs need the bytes (valid UTF-8); see str_char_boundary_specs.rs.
unsafe fn ceil(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true &*& i <= s.len();
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& i <= result &*& result <= s.len();
{
    s.ceil_char_boundary(i)
}

unsafe fn floor(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result <= s.len() &*& result <= i || s.len() < i;
{
    s.floor_char_boundary(i)
}

// Range indexing needs the bytes (valid UTF-8), and gives them back cut at the bound (G338; see slice_str_alive.rs).
unsafe fn tail_len(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..i] |-> take(i, bs) &*& [f](s as *u8 + i)[..s.len() - i] |-> drop(i, bs) &*& result == s.len() - i &*& i <= s.len();
{
    s[i..].len()
}

unsafe fn head_len(s: &str, i: usize) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..i] |-> take(i, bs) &*& [f](s as *u8 + i)[..s.len() - i] |-> drop(i, bs) &*& result == i &*& i <= s.len();
{
    s[..i].len()
}

unsafe fn last_char_len(s: &str) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
//@ ens [f](s as *u8)[..s.len()] |-> bs;
{
    match s.chars().next_back() {
        Some(c) => {
            //@ assert bs != [];
            c.len_utf8()
        }
        None => {
            //@ assert bs == [];
            0
        }
    }
}

unsafe fn find(x: u8, s: &[u8]) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result <= s.len() &*& result == s.len() || nth(result, bs) == x;
{
    match core::slice::memchr::memchr(x, s) {
        Some(i) => i,
        None => s.len(),
    }
}

unsafe fn rfind(x: u8, s: &[u8]) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result <= s.len() &*& result == s.len() || nth(result, bs) == x;
{
    match core::slice::memchr::memrchr(x, s) {
        Some(i) => i,
        None => s.len(),
    }
}

fn rev2() -> usize
//@ req true;
//@ ens result == 10;
{
    let mut it = (0..2).rev();
    let a = match it.next() { Some(i) => i, None => 100 };
    let b = match it.next() { Some(i) => i, None => 100 };
    let c = match it.next() { Some(i) => i, None => 9 };
    a + b + c
}

fn min_of(a: usize, b: usize) -> usize
//@ req true;
//@ ens result <= a &*& result <= b &*& result == a || result == b;
{
    cmp::min(a, b)
}

unsafe fn slices_eq(a: &[u8], b: &[u8]) -> bool
//@ req [?fa](a as *u8)[..a.len()] |-> ?xs &*& [?fb](b as *u8)[..b.len()] |-> ?bs;
//@ ens [fa](a as *u8)[..a.len()] |-> xs &*& [fb](b as *u8)[..b.len()] |-> bs &*& result == (xs == bs);
{
    *a == *b
}

// (a..b).rev() yields b - 1 first.
unsafe fn rev_first_wrong(n: usize) -> usize
//@ req 0 < n;
//@ ens result == 0; //~should_fail
{
    match (0..n).rev().next() {
        Some(i) => i,
        None => 0,
    }
}

// memchr's result, if any, holds x: it is not some other byte.
unsafe fn find_wrong(s: &[u8]) -> usize
//@ req [?f](s as *u8)[..s.len()] |-> ?bs;
//@ ens [f](s as *u8)[..s.len()] |-> bs &*& result == s.len() || nth(result, bs) == 1; //~should_fail
{
    match core::slice::memchr::memchr(0, s) {
        Some(i) => i,
        None => s.len(),
    }
}

fn main() {}
