#![allow(warnings)]
// Must be refused: an inline const with another body (zeroed instead of uninit).
use std::mem::MaybeUninit;
pub fn a<T, const N: usize>() -> [MaybeUninit<T>; N] { let raw = [const { MaybeUninit::zeroed() }; N]; raw }
pub fn b<const N: usize>() -> [u8; N] { [const { 7u8 }; N] }
fn main() {}
