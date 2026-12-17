// `s` lives until the end of the fn, so `*p` is fine.
#![allow(dead_code)]
pub unsafe fn f() -> u8 {
    let p: *const u8;
    let s = 7u8;
    let r = &s;
    p = r as *const u8;
    *p
}
fn main() {
    unsafe { f(); }
}
