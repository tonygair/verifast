pub const K: u8 = include!("k.in");
pub const S: &str = include_str!("s.txt");
pub fn a() -> u8 { 1 }
fn main() { println!("{} {} {}", K, S, a()); }
