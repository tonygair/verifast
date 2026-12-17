// BAD: `y` is a new local in each iteration, and `*q` reads the old one. Nothing touches memory between the end of the old `y` and the start of the new one.
pub unsafe fn f(n: usize) -> u8 {
    unsafe {
        let mut last: *mut u8 = std::ptr::null_mut();
        let s = &raw mut last;
        let mut i = 0;
        loop {
            let mut y: u8;
            let q = *s;
            if !q.is_null() && *q == 7 { return 1 }
            y = 7;
            *s = &raw mut y;
            if i == n { return 0 }
            i += 1;
        }
    }
}
fn main() { println!("{}", unsafe { f(2) }); }
