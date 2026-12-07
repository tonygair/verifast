// See any_in_struct.rs. The parameters of predicate constructors cannot contain a function from `any` either.

struct S<T> { a: T }

/*@

inductive P = p(fix(any, bool));

pred_ctor q(s: S<P>)() = true; //~should_fail

@*/

fn main() {}
