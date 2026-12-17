// See lifetime_kind_struct.rs. Here G is fine, but its lifetime parameter is given a type.

pub struct R<'a, T> { r: &'a T }

/*@

inductive G<'a> = g(fix(R<'a, u8>, bool));
inductive D = other | mk(G<D>); //~should_fail

@*/

fn main() {}
