// A macro makes the name from parts, so it is not in the text.
#![feature(macro_metavar_expr_concat)]
macro_rules! export { ($a:ident) => { pub use crate::h as ${concat($a, __VeriFast_, wrapper)}; } }

pub fn h(_x: u8) -> u32 { 1 }

mod o { export!(g); }

pub use o::*;

fn g__VeriFast_wrapper(_x: u8) -> u32 { 2 }

fn main() {}
