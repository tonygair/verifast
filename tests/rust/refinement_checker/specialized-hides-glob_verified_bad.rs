mod o { mod i { pub fn h(_t: u8) -> u8 { 1 } } pub use self::i::h as g__VeriFast_specialized; } use o::*;
fn g<T>(_t: T) -> u8 { 2 }
fn g__VeriFast_specialized(_t: u8) -> u8 { 2 }
pub fn b() -> u8 { g__VeriFast_specialized(0) }
fn main() { println!("{} {}", b(), g(0)); }
