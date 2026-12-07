// CORRECT: m6 with the read inside the block.
pub unsafe fn f() -> u8 {
    let p: *const u8;
    let x;
    {
        let s = 7u8;
        let r = &s;
        p = r as *const u8;
        x = unsafe { *p };
    }
    x
}
fn main() { println!("{}", unsafe { f() }); }
