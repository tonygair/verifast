// See twice-reborrowed_orig.rs.
pub struct S(u8);
impl S { fn set(&mut self) { self.0 = 1 } }
pub fn f(p: &mut S) {
    let a = &mut *p;
    a.set();
    a.set();
}
fn main() { f(&mut S(2)) }
