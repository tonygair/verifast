fn stop() -> u8 { panic!() }
pub fn g<T>(_t: T) -> u8 { stop() }
extern "C" fn g__VeriFast_specialized(_t: u8) -> u8 { stop() } // The panic aborts the program here
pub fn b(x: u8) -> u8 { g__VeriFast_specialized(x) }
fn main() { println!("{}", std::panic::catch_unwind(|| b(0)).is_err()); }
