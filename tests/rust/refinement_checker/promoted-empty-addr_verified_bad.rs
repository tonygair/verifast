#![allow(warnings)]
// Two empty arrays need not have the same address.
fn pair<'a, X>(r: &'a [X; 0], s: &'a [X; 0]) -> (&'a [X; 0], &'a [X; 0]) { (r, s) }
pub fn a<'a, X>() -> (&'a [X; 0], &'a [X; 0]) { let r: &'a [X; 0] = &[]; let s: &'a [X; 0] = &[]; pair(r, r) }
fn main() { let (r, s) = a::<u64>(); println!("{:?}", r as *const _ == s as *const _); }
