#![allow(warnings)]
pub struct S<T>(T); pub trait Q { fn m(&self) -> u8 { 2 } } impl<T> Q for S<T> {}
impl<T: Copy> S<T> { pub fn m(&self) -> u8 { 1 } } impl<T> S<T> { }
pub fn b() -> u8 { S(String::new()).m() } fn main() { println!("{}", b()); }
