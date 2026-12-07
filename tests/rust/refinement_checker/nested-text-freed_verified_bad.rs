struct Owner(*mut u8);
impl Drop for Owner {
    fn drop(&mut self) { unsafe { drop(Box::from_raw(self.0)); } }
}
struct Reader(*mut u8);
impl Drop for Reader {
    fn drop(&mut self) { unsafe { let v = *self.0; println!("read {}", v); } }
}
impl Reader {
    fn get(&self) -> u8 { 0 }
}

pub fn f() {
    struct Local(u8);
    fn g<T>(_x: T) {}
    g::<u8>(Local(3).0);
    let p = Box::into_raw(Box::new(7u8));
    let _a = Owner(p);
    match Reader(p).get() { _ => {} }
    // This makes the `match` a statement: the Reader is dropped before _a, and the use after free is gone.
    fn g__VeriFast_specialized1(_x: u8) {}
}

fn main() { f(); }
