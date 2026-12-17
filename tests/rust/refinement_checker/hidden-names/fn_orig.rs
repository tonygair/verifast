// This crate gives its users the fn in foo::fns, but does not write its name.
pub use foo::fns::*;

pub fn f() -> u32 { 2 }

fn main() {}
