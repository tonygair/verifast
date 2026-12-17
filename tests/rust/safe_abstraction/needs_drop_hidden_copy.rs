pub trait Tr { type A: Copy; }
pub struct Outer<T: Tr> { w: T::A }
//@ pred<T> <Outer<T>>.own(t, s) = true;
fn main() {}
