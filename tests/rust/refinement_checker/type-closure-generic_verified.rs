pub fn f<T>(x: usize) -> usize { let c = |a: usize| a + std::mem::size_of::<T>(); let d = |a: usize| a * std::mem::size_of::<T>(); let p: fn(usize) -> usize = c; let r = p(x); r }
fn main() { println!("{}", f::<u16>(0)); }
