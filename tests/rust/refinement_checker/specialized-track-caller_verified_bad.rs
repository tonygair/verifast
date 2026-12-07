#[track_caller]
fn g<T>(_t: T) -> u32 { std::panic::Location::caller().line() }
fn g__VeriFast_specialized(_t: u8) -> u32 { std::panic::Location::caller().line() }
pub fn b(x: u8) -> u32 { g__VeriFast_specialized(x) }
fn main() { println!("{}", b(0)); }
