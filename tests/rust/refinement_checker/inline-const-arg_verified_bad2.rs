// The wrapper does not pass the constant on
pub fn g(x: u8, y: u8) -> u8 { x ^ y }

fn g__VeriFast_wrapper(x: u8, _y: u8) -> u8 { g(x, x) }

pub fn f(x: u8) -> u8 {
    g__VeriFast_wrapper(x, 10)
}

fn main() {}
