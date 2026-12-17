// `y` is one local for all iterations, so `*q` is fine.
pub unsafe fn f(n: usize) -> u8 {
    unsafe {
        let mut last: *mut u8 = std::ptr::null_mut();
        let s = &raw mut last;
        let mut i = 0;
        let mut y: u8;
        loop {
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
