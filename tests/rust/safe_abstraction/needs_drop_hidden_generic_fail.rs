// An associated type of a type parameter can have drop glue, unless it is Copy (see needs_drop_hidden_copy.rs).
pub trait Tr { type A; }
pub struct Outer<T: Tr> { w: T::A } //~should_fail
//@ pred<T> <Outer<T>>.own(t, s) = true;
fn main() {}
