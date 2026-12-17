// The same for a specialized copy
pub use foo::copies::*;

fn g<R: Copy>(_r: R) -> u32 { 2 }

fn g__VeriFast_specialized(_r: u8) -> u32 { 2 }

pub fn f(x: u8) -> u32 { g__VeriFast_specialized(x) }

fn main() {}
