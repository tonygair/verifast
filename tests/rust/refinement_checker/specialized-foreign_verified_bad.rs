#![allow(dead_code)]

// A specialized copy must have a body: nobody can compare this one with `puts`.
extern "C" {
    fn puts(s: *const u8) -> i32;
    fn puts__VeriFast_specialized(s: *const u8) -> i32;
}

pub fn g(s: *const u8) -> i32 {
    unsafe { puts__VeriFast_specialized(s) }
}

fn main() { g("hello\0".as_ptr()); }
