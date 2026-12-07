#![allow(warnings)]
pub enum E { alloc1, alloc2 }
pub static X: u8 = 1;

pub fn f() -> (&'static u8, E) { (&X, E::alloc1) }

fn main() {}
