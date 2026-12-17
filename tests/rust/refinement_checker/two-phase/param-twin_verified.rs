pub trait Set {
    fn set(self, x: u8);
}
impl Set for &mut u8 {
    fn set(self, x: u8) {
        *self = x
    }
}
pub fn give<T: Set>(x: T, y: u8) {
    x.set(y)
}
pub unsafe fn f(p: &mut u8, x: *const u8) {
    unsafe { give::<&mut u8>(p, *x) }
}
fn main() {
    unsafe { f(&mut 3, &4) }
}
