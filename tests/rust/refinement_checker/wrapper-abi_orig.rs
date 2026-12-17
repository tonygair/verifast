#![allow(warnings)]
fn stop() -> u8 { panic!() }

pub fn b(x: u8) -> u8 { stop() }
fn main() { println!("{}", std::panic::catch_unwind(|| b(0)).is_err()); }
