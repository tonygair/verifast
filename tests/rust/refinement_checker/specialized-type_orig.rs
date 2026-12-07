fn g<T, U>(_x: U) -> usize { std::mem::size_of::<T>() }

pub fn f() -> usize { g::<u8, usize>(0) }

fn main() { println!("{}", f()); }
