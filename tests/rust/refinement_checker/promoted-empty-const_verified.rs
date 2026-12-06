#![allow(warnings)]
// Two constants that are empty arrays have the same value: none. Which address a reference to one gets is unspecified anyway (G134).
pub trait T { const E1: [u8; 0]; const E2: [u8; 0]; } impl T for u8 { const E1: [u8; 0] = []; const E2: [u8; 0] = []; }
pub fn a<X: T>() -> &'static [u8; 0] { &X::E2 }
fn main() { println!("{:?}", a::<u8>()); }
