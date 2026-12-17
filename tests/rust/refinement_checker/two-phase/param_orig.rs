// The reference itself is given to the call, which ends x. So the last line is undefined behavior in Stacked Borrows.
pub trait Set {
    fn set(self);
}
impl Set for &mut u8 {
    fn set(self) {
        *self = 1
    }
}
pub fn give<T: Set>(x: T) {
    x.set()
}
pub fn f(p: &mut u8) {
    unsafe {
        let x = &raw mut *p;
        give(p);
        *x = 2;
    }
}
fn main() {
    f(&mut 3)
}
