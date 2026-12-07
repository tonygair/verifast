// `y` is declared one step earlier, which is fine: nothing can point to it before.
pub unsafe fn f(a: *mut u8) -> u8 {
    unsafe {
        let mut y: u8;
        *a = 1;
        y = 7u8;
        let p = &raw mut y;
        *a = 2;
        *p
    }
}
fn main() { let mut a = 0; println!("{}", unsafe { f(&raw mut a) }); }
