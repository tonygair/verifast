// The length names the crate, which links it. The length is 8 in both.
pub fn f() -> u8 {
    let _x: [u8; std::mem::size_of_val(&alloc7::N)] = [0; 8];
    1
}
