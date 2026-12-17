fn g<T, U>(_x: U) -> usize { std::mem::size_of::<T>() }
fn g__VeriFast_specialized<T>(_x: usize) -> usize { std::mem::size_of::<T>() }

pub fn f() -> usize { g__VeriFast_specialized::<u16>(0) }

fn main() { println!("{}", f()); }
