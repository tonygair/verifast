// A function with a const generic parameter: rustc gives it a ConstArgHasType clause (`N: usize`).

pub fn tagged<const N: usize>(x: u8) -> u8
{
    x
}

fn main() {}
