// As nested-text-drops_orig.rs, but the tail expression is that of a nested block.
pub struct D(u8);
impl Drop for D { fn drop(&mut self) { println!("drop {}", self.0); } }
impl D { fn get(&self) -> u8 { self.0 } }

pub fn f(b: bool) {
    struct Local(u8);
    if b { let _a = D(1); match D(2).get() { _ => {} } }
}

fn main() { f(true); }
