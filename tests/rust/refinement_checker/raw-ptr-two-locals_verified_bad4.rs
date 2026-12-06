pub unsafe fn f(a: usize) -> usize {
    let mut x = a; let mut y = a;
    let p = &raw mut x; let q = &raw mut y;
    let r = x;
    unsafe { *p = 1; *q = 2; }
    r
}
pub unsafe fn g(a: usize) -> *const usize { let mut x = a; &raw const x }
fn main() {}
