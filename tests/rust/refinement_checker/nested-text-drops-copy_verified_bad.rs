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
    // This makes the `match` a statement: D(2) is dropped before _a.
    fn g__VeriFast_specialized1(_x: u8) {}
}

fn main() { f(); }
