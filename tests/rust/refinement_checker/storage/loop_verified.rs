// The same; `y` is declared on its own line, still inside the loop, and the pointer gets a name.
pub unsafe fn f(n: usize) -> u8 {
    unsafe {
        let mut last: *mut u8 = std::ptr::null_mut();
        let s = &raw mut last;
        let mut i = 0;
        loop {
            let mut y: u8;
            y = 7;
            let p = &raw mut y;
            *s = p;
            if **s != 7 { return 1 }
            if i == n { return 0 }
            i += 1;
        }
    }
}
fn main() { println!("{}", unsafe { f(2) }); }
