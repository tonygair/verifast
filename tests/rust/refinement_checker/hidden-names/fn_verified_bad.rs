// The private fn hides foo's. Then `use this_crate::*` no longer gives a user of this crate that name, and the user's call can mean another fn.
pub use foo::fns::*;

fn g__VeriFast_wrapper(_x: u8) -> u32 { 2 }

pub fn f() -> u32 { 2 }

fn main() {}
