// The second impl's f has a `let` more; its closure is the same.
#![feature(specialization)]
#![allow(dead_code, incomplete_features)]
pub trait Special {}
pub trait Tr { fn f(x: Option<u8>) -> Option<u8>; }
fn call<F: FnOnce(u8) -> u8>(f: F, x: u8) -> u8 { f(x) }
impl<T> Tr for T {
    default fn f(_x: Option<u8>) -> Option<u8> { Some(call(|y: u8| y, 1)) }
}
impl<T: Special> Tr for T {
    fn f(_x: Option<u8>) -> Option<u8> { let r = call(|y: u8| y | 1, 4); Some(r) }
}
fn main() {}
