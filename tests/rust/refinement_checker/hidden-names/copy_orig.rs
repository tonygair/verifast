pub use foo::copies::*;

fn g<R: Copy>(_r: R) -> u32 { 2 }

pub fn f(x: u8) -> u32 { g(x) }

fn main() {}
