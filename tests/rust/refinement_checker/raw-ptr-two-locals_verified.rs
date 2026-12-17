pub unsafe fn f(a: usize) -> usize {
    let mut x = a; let mut y = a;
    let p = &raw mut x; let q = &raw mut y;
    unsafe { *p = 1; *q = 2; }
    let r = x; r
}
pub unsafe fn g(a: usize) -> *const usize { let mut x = a; let p = &raw const x; p }
fn main() {}
