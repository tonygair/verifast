// The `for` written out, with braces: `iter` ends right after the loop, too. Must be accepted.
pub unsafe fn f(a: *mut usize, n: usize) {
    {
        let mut iter = (0..n).into_iter();
        loop {
            let r = &mut iter;
            match r.next() {
                None => break,
                Some(i) => unsafe { *a = i; }
            }
        }
    }
    unsafe { *a = 7; }
}
fn main() { let mut a = 0; unsafe { f(&raw mut a, 3) }; println!("{a}"); }
