// See lifetime_kind_struct.rs. Here G<A> would hold a function from a struct with an `any` in it, and it would be cast to `any` (see any_in_struct.rs).

struct S<T> { a: T }

/*@

inductive G<'a> = g(fix(S<'a>, bool)); //~should_fail
inductive A = a(any);

fix up(x: any) -> any { x }
fix cast(x: G<A>) -> any { up(x) }

@*/

fn main() {}
