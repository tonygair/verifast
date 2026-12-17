// CORRECT, with each of the two copies. The range iterator of the `for` ends right after the loop.
pub unsafe fn f(a: *mut usize, n: usize) {
    for i in 0..n {
        unsafe { *a = i; }
    }
    unsafe { *a = 7; }
}
fn main() { let mut a = 0; unsafe { f(&raw mut a, 3) }; println!("{a}"); }
