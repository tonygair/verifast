fn a() -> u8 { 1 } fn b() -> u8 { 2 }
pub fn f() -> &'static [fn() -> u8; 1] { const P: &[fn() -> u8; 1] = &[a]; P }
fn main() { println!("{}", f()[0]()); }
