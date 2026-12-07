// As local_orig.rs: the two fields of a union are the same memory.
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
    unsafe { Set::set(&mut *p, u.a) }
}
fn main() {
    f(U { a: 2 })
}
