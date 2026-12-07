pub struct D(u8);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); } }
impl D { fn get(&self) -> u8 { self.0 } }

pub fn f() {
    macro_rules! two { () => { 2 } }
    let _a = D(1);
    match D(two!()).get() { _ => {} }
    fn h__VeriFast_wrapper() {}
}

fn main() { f(); }
