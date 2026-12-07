// See datatype_behind_pointer.rs. This S has no associated type in it, so S<*ToFn1> contains no ToFn1. But VeriFast doesn't look at the fields of a struct.

pub struct S<T> { a: T }

/*@

inductive ToFn = to_fn(*ToFn1, S<*ToFn1>); //~should_fail
inductive ToFn1 = to_fn1(fix(ToFn, bool));

@*/

fn main() {}
