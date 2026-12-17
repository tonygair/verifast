// The array length has an impl inside.
pub struct S;
pub fn f(a: [u8; 2]) -> u8 { let b: [u8; { impl Drop for S { fn drop(&mut self) { loop {} } } 2 }] = a; b[0] }
fn main() {}
