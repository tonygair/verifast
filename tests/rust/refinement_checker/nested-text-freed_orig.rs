// As nested-text-drops_orig.rs, but here the order of the drops makes a use after free: Reader's drop reads what Owner's drop has freed.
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
}

fn main() { f(); }
