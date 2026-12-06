pub const K: u8 = include!("k.in");
pub const S: &str = include_str!("s.txt");
pub fn a() -> u8 { let r = 1; r } /* The included files are the same. */
fn main() { println!("{} {} {}", K, S, a()); }
