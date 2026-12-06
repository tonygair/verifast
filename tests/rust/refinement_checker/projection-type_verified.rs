// Generic arguments that are associated-type projections.
trait Two { type A; type B; }
fn id<X: Copy>(x: X) -> X { x }
fn f<T: Two<A: Copy>>(a: T::A) -> T::A { let r = id::<T::A>(a); r }
fn main() {}
