// rustc calls both type parameters of f and of g `impl Copy`.
pub fn g(_a: impl Copy, _b: impl Copy) -> u8 { 1 }
pub fn f(a: impl Copy, b: impl Copy) -> usize { let r = std::mem::size_of_val(&a); r }
pub fn h(a: impl Fn(u8) -> u8, b: impl Fn(u8) -> u8) -> u8 { let x = a(1); x ^ b(2) }
fn main() {}
