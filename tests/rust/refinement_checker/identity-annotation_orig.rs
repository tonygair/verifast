// The verified crate writes a type that this one leaves out. Its array length is a constant of its own.
pub struct S;
pub fn f(a: [u8; 2]) -> u8 { let b = a; b[0] }
fn main() {}
