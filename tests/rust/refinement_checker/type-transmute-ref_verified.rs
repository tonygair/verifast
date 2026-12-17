use std::mem::MaybeUninit;
#[repr(C)] pub struct A<'a> { r: &'a usize, a: u8, b: u32 }
pub struct B<'a> { r: &'a usize, a: u8, b: u32 }
pub fn f(n: usize) -> [MaybeUninit<u8>; 16] { let k = n; let r = unsafe { std::mem::transmute::<A, [MaybeUninit<u8>; 16]>(A { r: &k, a: 1, b: 2 }) }; r }
fn main() { println!("{}", unsafe { f(7)[8].assume_init() }); }
