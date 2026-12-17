#[unsafe(no_mangle)]
extern "C" fn g(x: u8) -> u8 { x ^ 1 }

pub fn f(x: u8) -> u8 { g(x) }

fn main() {}
