pub fn g(x: u8, y: u8) -> u8 { x ^ y }

pub fn f(x: u8) -> u8 {
    g(x, 10)
}

fn main() {}
