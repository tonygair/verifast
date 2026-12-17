#![allow(warnings)]
#![feature(macro_metavar_expr_concat)]
macro_rules! import { ($a:ident) => { pub use crate::h as ${concat($a, __VeriFast_, specialized)}; } }
macro_rules! call { ($a:ident, $e:expr) => { ${concat($a, __VeriFast_, specialized)}($e) } }
pub fn h(_t: u8) -> u8 { 1 }
mod o { import!(g); }
use o::*;
fn g<T>(_t: T) -> u8 { 2 }
fn g__VeriFast_specialized(_t: u8) -> u8 { 2 }
pub fn b() -> u8 { call!(g, 0) }
fn main() { println!("{}", b()); }
