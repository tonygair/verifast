// What these globs bring in has no such names, though foo does.
pub use foo::other::*;
pub use std::cmp::Ordering::*;

pub mod m {
    pub use super::*;
}

fn g__VeriFast_wrapper(x: u8) -> u32 { k(x) }

pub fn f(x: u8) -> u32 { g__VeriFast_wrapper(x) }

fn main() {}
