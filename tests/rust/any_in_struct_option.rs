// See any_in_struct.rs. Here the struct is the type argument of the datatype that is cast.

struct S<T> { a: T }

/*@

inductive P = p(fix(any, bool));

fix up(a: any) -> any { a }
fix cast(x: option<S<P>>) -> any { up(x) } //~should_fail

@*/

fn main() {}
