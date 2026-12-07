// `s` lives until the end of the fn, but nothing reads it after the original's block.
pub unsafe fn f() -> u8 {
    let p: *const u8;
    let x;
    let s = 7u8;
    let r = &s;
    p = r as *const u8;
    x = unsafe { *p };
    x
}
fn main() { println!("{}", unsafe { f() }); }
