// See lifetime_kind_struct.rs. Here the lifetime parameter is that of a trait, and the type argument is in a projection.

pub struct X {}
pub trait Tr<'x> { type A; }
impl<'x> Tr<'x> for X { type A = &'x u8; }

/*@

inductive D = other;

fix ok<'a>(e: <X as Tr<'a>>::A) -> bool { true }
fix bad(e: <X as Tr<D>>::A) -> bool { true } //~should_fail

@*/

fn main() {}
