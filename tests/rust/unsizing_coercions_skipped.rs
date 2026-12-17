// With -skip_specless_fns, unsizing coercions that are not supported (see unsizing_coercions.rs) do no harm in functions without a spec, such as a derived Debug::fmt.
#![allow(dead_code)]
use std::fmt::Debug;

#[derive(Debug)]
pub struct Entry { f: u64, e: i16, digits: [u8; 4], small: bool }

static POWERS: [(u64, i16); 3] = [(1, 0), (10, 1), (100, 2)];

fn power(i: usize) -> (u64, i16) {
    let powers: &[(u64, i16)] = &POWERS;
    powers[i]
}

fn debug(entry: &Entry) -> &dyn Debug { entry }

fn elements<const N: usize>(a: &[u8; N]) -> &[u8] { a }

unsafe fn length(a: *const [u8; 4]) -> usize
//@ req true;
//@ ens result == 4;
{
    let s: *const [u8] = a;
    s.len()
}

fn main() {}
