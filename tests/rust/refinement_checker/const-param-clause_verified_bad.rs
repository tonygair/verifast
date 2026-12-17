// Must be rejected: the const generic parameter has a different type (u32 instead of usize).

pub fn tagged<const N: u32>(x: u8) -> u8 {
    x
}

fn main() {}
