#![allow(warnings)]
pub fn f() -> u8 {
    #[unsafe(no_mangle)] extern "C" fn getppid() -> i32 { 42 }
    1
}
