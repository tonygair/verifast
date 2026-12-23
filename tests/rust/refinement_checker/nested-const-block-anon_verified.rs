#![allow(warnings)]
// The same inline consts (same text and MIR), in fns whose code differs otherwise.
use std::mem::MaybeUninit;
pub fn a<T, const N: usize>() -> [MaybeUninit<T>; N] { let raw = [const { MaybeUninit::uninit() }; N]; let r = raw; r }
pub fn b<const N: usize>() -> [u8; N] { let r = [const { 7u8 }; N]; r }
fn main() {}
