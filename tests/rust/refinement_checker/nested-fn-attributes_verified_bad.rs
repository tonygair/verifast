#![allow(warnings)]
// These attributes do not matter to anything but the code that uses the fn or struct.
pub fn f(x: u8) -> u8 {
    fn only_here() {
        #[unsafe(export_name = "getppid")] extern "C" fn deeper() -> i32 { 42 }
    }
    x
}
pub fn g(x: u8) -> u8 {
    x
}
fn main() {}
