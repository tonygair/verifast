pub trait Tr { type A; }
impl Tr for u8 { type A = u16; }
pub struct W<T: Tr> { v: T::A }
pub struct Arr<T> { v: [T; 2] }
pub struct Outer { w: W<u8>, m: Arr<u32> }
//@ pred <Outer>.own(t, s) = true;
fn main() {}
