// Drop glue hidden behind a generic struct and a projection.
pub struct Glue { x: u8 }
impl Drop for Glue { fn drop(&mut self) {} }
//@ pred <Glue>.own(t, s) = true;
pub trait Tr { type A; }
impl Tr for u8 { type A = Glue; }
pub struct W<T: Tr> { v: T::A }
pub struct Outer { w: W<u8> } //~should_fail
//@ pred <Outer>.own(t, s) = true;
fn main() {}
