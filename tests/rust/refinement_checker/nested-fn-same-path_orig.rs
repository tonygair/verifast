#![allow(warnings)]
#![feature(specialization)]
 pub trait Sp {} pub trait Tr { fn f() -> u8; } impl<T> Tr for T { default fn f() -> u8 { const C: u8 = 1; fn h() -> u8 { C } h() } } impl<T: Sp> Tr for T { fn f() -> u8 { const C: u8 = 1; fn h() -> u8 { C } h() } }
fn main() {}
