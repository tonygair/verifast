fn stop() -> u8 { panic!() }
pub fn g<T>(_t: T) -> u8 { stop() }

pub fn b(x: u8) -> u8 { g(x) }
fn main() { println!("{}", std::panic::catch_unwind(|| b(0)).is_err()); }
