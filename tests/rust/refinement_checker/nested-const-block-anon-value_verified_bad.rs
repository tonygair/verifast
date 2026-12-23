#![allow(warnings)]
// Must be refused: an inline const with another value (8 instead of 7), at the same path.
use std::mem::MaybeUninit;
pub fn a<T, const N: usize>() -> [MaybeUninit<T>; N] { let raw = [const { MaybeUninit::uninit() }; N]; raw }
pub fn b<const N: usize>() -> [u8; N] { [const { 8u8 }; N] }
fn main() {}
