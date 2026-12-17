// CORRECT: a local of the loop body whose address is taken, used only within its own iteration.
pub unsafe fn f(n: usize) -> u8 {
    unsafe {
        let mut last: *mut u8 = std::ptr::null_mut();
        let s = &raw mut last;
        let mut i = 0;
        loop {
            let mut y: u8 = 7;
            *s = &raw mut y;
            if **s != 7 { return 1 }
            if i == n { return 0 }
            i += 1;
        }
    }
}
fn main() { println!("{}", unsafe { f(2) }); }
