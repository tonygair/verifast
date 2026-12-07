#![allow(warnings)]
#![feature(macro_metavar_expr_concat)]
macro_rules! import { ($a:ident) => { pub use crate::h as ${concat($a, __VeriFast_, wrapper)}; } }
macro_rules! call { ($a:ident, $e:expr) => { ${concat($a, __VeriFast_, wrapper)}($e) } }
pub fn h(_t: u8) -> u8 { 1 }
mod o { import!(g); }
use o::*;
fn g__VeriFast_wrapper(_t: u8) -> u8 { 2 }
pub fn b() -> u8 { call!(g, 0) }
fn main() { println!("{}", b()); }
