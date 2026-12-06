// Another constant
pub fn g(x: u8, y: u8) -> u8 { x ^ y }

fn g__VeriFast_wrapper(x: u8, y: u8) -> u8 { g(x, y) }

pub fn f(x: u8) -> u8 {
    g__VeriFast_wrapper(x, 11)
}

fn main() {}
