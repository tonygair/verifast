// See any_in_struct.rs and datatype_behind_pointer.rs: W<*P> contains a P.

pub trait Tr { type A; }
impl<T> Tr for *mut T { type A = T; }
pub struct W<T: Tr> { a: T::A }

/*@

inductive P = p(fix(any, bool));

fix up(a: any) -> any { a }
fix cast(x: option<W<*P>>) -> any { up(x) } //~should_fail

@*/

fn main() {}
