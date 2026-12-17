#[repr(C)] pub struct A { r: usize, a: u8, b: u32 }
pub struct B { r: usize, a: u8, b: u32 }
pub fn f(n: usize) -> u8 { let s = A { r: n, a: 1, b: 2 }; let p = &raw const s as *const u8; let r = unsafe { *p.add(8) }; r }
fn main() { println!("{}", f(7)); }
