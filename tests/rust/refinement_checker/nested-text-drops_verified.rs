pub struct D(u8);
impl Drop for D {
    fn drop(&mut self) { println!("drop {}", self.0); }
}
impl D {
    fn get(&self) -> u8 { self.0 }
}

pub fn f() {
    // Harmless: the `match` is still the tail expression.
    fn g__VeriFast_specialized1(_x: u8) {}
    struct Local(u8);
    fn g<T>(_x: T) {}
    g::<u8>(Local(3).0);
    let _a = D(1);
    match D(2).get() { _ => {} }
}

fn main() { f(); }
