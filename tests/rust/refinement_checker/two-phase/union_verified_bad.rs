#[derive(Clone, Copy)]
pub union U {
    a: usize,
    b: usize,
}
pub trait Set {
    fn set(self, x: usize);
}
impl Set for &mut usize {
    fn set(self, x: usize) {
        *self = x
    }
}
pub fn f(mut u: U) {
    let p = &raw mut u.b;
    unsafe {
        let r = &mut *p;
        r.set(u.a)
    }
}
fn main() {
    f(U { a: 2 })
}
