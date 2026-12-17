#[track_caller]
fn g<T>(_t: T) -> u32 { std::panic::Location::caller().line() }

pub fn b(x: u8) -> u32 { g(x) }
fn main() { println!("{}", b(0)); }
