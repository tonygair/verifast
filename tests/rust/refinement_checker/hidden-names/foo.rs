// A crate with names that are like those of wrapper fns
pub mod fns {
    pub fn g__VeriFast_wrapper(_x: u8) -> u32 { 1 }
}

#[derive(Clone, Copy)]
pub enum E { A, B__VeriFast_wrapper }

pub mod through_bar {
    pub use bar::*;
}

mod a { pub fn i__VeriFast_wrapper(_x: u8) -> u32 { 1 } }
mod b { pub fn i__VeriFast_wrapper(_x: u8) -> u32 { 3 } }

#[allow(ambiguous_glob_reexports)]
pub mod ambiguous {
    pub use crate::a::*;
    pub use crate::b::*;
}

pub mod copies {
    pub fn g__VeriFast_specialized(_x: u8) -> u32 { 1 }
}

pub mod other {
    pub fn k(_x: u8) -> u32 { 1 }
}
