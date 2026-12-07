pub struct D(u8);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); } }
impl D { fn get(&self) -> u8 { self.0 } }

pub fn f() {
    static S: u8 = 0;
    let _a = D(1);
    match D(2).get() { _ => {} }
    fn h__VeriFast_wrapper() {}
}

fn main() { f(); }
