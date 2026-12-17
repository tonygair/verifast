#![allow(warnings)]
pub struct S<T>(T); pub trait Q { fn m(&self) -> u8 { 2 } } impl<T> Q for S<T> {}
impl<T: Copy> S<T> { } impl<T> S<T> { pub fn m(&self) -> u8 { let r = 1; r } }
pub fn b() -> u8 { S(String::new()).m() } fn main() { println!("{}", b()); }
