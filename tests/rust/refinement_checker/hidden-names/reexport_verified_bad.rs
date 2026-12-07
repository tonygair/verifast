// The same for a fn that foo has from another crate, through a glob of its own
pub use foo::through_bar::*;

fn h__VeriFast_wrapper(_x: u8) -> u32 { 2 }

pub fn f() -> u32 { 2 }

fn main() {}
