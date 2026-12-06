#![allow(warnings)]
// The address of an empty array is aligned for its element type.
fn addr<Z>(r: &[Z; 0]) -> usize { r as *const [Z; 0] as usize }
pub fn a<X, Y>(x: X, y: Y) -> *const u8 { let r: &[X; 0] = &[]; r as *const [X; 0] as *const u8 }
fn main() { println!("{:?}", a::<u64, u8>(1, 2)); }
