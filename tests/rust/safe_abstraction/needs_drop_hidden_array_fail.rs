// Drop glue hidden behind a generic struct and an array.
pub struct Glue { x: u8 }
impl Drop for Glue { fn drop(&mut self) {} }
//@ pred <Glue>.own(t, s) = true;
pub struct W<T> { v: [T; 2] }
pub struct Outer { w: W<Glue> } //~should_fail
//@ pred <Outer>.own(t, s) = true;
fn main() {}
