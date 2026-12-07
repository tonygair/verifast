// With the type written out, the argument is a two-phase reborrow of p, which does not end x.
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
        give::<&mut u8>(p);
        *x = 2;
    }
}
fn main() {
    f(&mut 3)
}
