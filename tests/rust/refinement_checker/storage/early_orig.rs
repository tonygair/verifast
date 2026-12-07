// CORRECT: a local whose address is taken, declared where it is first used.
pub unsafe fn f(a: *mut u8) -> u8 {
    unsafe {
        *a = 1;
        let mut y = 7u8;
        let p = &raw mut y;
        *a = 2;
        *p
    }
}
fn main() { let mut a = 0; println!("{}", unsafe { f(&raw mut a) }); }
