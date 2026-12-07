// See datatype_in_struct.rs. A datatype that contains a predicate over itself is refused too, also if there is a struct in between.

struct S<T> { a: T }

/*@

inductive D = mk(pred(S<D>)); //~should_fail

@*/

fn main() {}
