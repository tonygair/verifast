#![allow(warnings)]
fn stop() -> u8 { panic!() }
extern "C" fn stop__VeriFast_wrapper() -> u8 { stop() }
pub fn b(x: u8) -> u8 { stop__VeriFast_wrapper() }
fn main() { println!("{}", std::panic::catch_unwind(|| b(0)).is_err()); }
