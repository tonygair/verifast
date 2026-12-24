#![allow(dead_code)]
pub trait MyEq { fn eq(&self, other: &Self) -> bool; }
impl<T: PartialEq> MyEq for T { fn eq(&self, other: &Self) -> bool { self == other } }
pub fn f<I: PartialEq + Copy>(a: I, b: I) -> bool { a == b }
