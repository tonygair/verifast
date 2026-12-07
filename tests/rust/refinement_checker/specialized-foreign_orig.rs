#![allow(dead_code)]

extern "C" {
    fn puts(s: *const u8) -> i32;
}

pub fn g(s: *const u8) -> i32 {
    unsafe { puts(s) }
}

fn main() { g("hello\0".as_ptr()); }
