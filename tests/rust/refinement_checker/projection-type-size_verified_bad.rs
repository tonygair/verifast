// Two projections of one type parameter are different types.
trait Two { type A; type B; }
fn f<T: Two>() -> usize { std::mem::size_of::<T::B>() }
fn main() {}
