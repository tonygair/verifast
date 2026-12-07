#![allow(warnings)]
pub trait Tr {}
impl Tr for u8 {}
impl Tr for u64 {}
pub fn f(a: impl Tr, b: impl Tr) -> usize {
    let x = None;
    return std::mem::size_of_val(&x);
    let _ = [x, Some(b)];
}
fn main() { println!("{}", f(1u8, 2u64)); }
