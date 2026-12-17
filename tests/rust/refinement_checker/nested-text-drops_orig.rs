// f is compared as text, because it declares a type.
// The `match` is its tail expression, so (before edition 2024) the temporary D(2) is dropped after _a.
pub struct D(u8);
impl Drop for D {
    fn drop(&mut self) { println!("drop {}", self.0); }
}
impl D {
    fn get(&self) -> u8 { self.0 }
}

pub fn f() {
    struct Local(u8);
    fn g<T>(_x: T) {}
    g::<u8>(Local(3).0);
    let _a = D(1);
    match D(2).get() { _ => {} }
}

fn main() { f(); }
