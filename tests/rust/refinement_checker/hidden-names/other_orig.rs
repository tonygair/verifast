// What these globs bring in has no such names, though foo does.
pub use foo::other::*;
pub use std::cmp::Ordering::*;

pub mod m {
    pub use super::*;
}

pub fn f(x: u8) -> u32 { k(x) }

fn main() {}
