// The copy borrows once more and uses that borrow twice. The public version refuses this pair; a pairing that passed over the original's
// first two-phase borrow accepted it (G404). Both programs are clean in Miri, but the copy is not checked to be the same.
pub struct S(u8);
impl S { fn set(&mut self) { self.0 = 1 } }
pub fn f(p: &mut S) {
    p.set();
    p.set();
}
fn main() { f(&mut S(2)) }
