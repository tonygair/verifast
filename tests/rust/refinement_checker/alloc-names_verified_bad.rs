#![allow(warnings)]
pub enum E { alloc1, alloc2 }
pub static X: u8 = 1;

// In its MIR, rustc writes `{alloc1: &u8}` for `&X`, with a number that can be another one in the other crate. So the text that the checker
// compares must not have that number. But it must have the whole name of the variant: otherwise it is the same for both crates.
pub fn f() -> (&'static u8, E) { (&X, E::alloc2) }

fn main() {}
