#![allow(dead_code)] //~should_fail

// -assume_no_provenance is refused for Rust. It would give each pointer the null provenance, whose only address is 0. A pointer that is not
// null would then be a contradiction, and this safe function, which reads address 8, would be accepted.
pub fn read_address_8(x: *const u8) -> u8 {
    if x as usize != 0 {
        let n: *const u8 = 8 as *const u8;
        unsafe { *n }
    } else {
        0
    }
}

fn main() {}
