#![allow(warnings)]
// An inline const in a fn that also has const arguments (AnonConsts: the N of `[x; N]` and of `[T; N]`), as in Vec's IntoIter::next_chunk.
use std::mem::MaybeUninit;
pub fn a<T, const N: usize>() -> [MaybeUninit<T>; N] { let raw = [const { MaybeUninit::uninit() }; N]; raw }
pub fn b<const N: usize>() -> [u8; N] { [const { 7u8 }; N] }
fn main() {}
