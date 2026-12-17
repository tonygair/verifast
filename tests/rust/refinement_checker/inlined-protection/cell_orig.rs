// No raw pointers are needed: `c` can point to the same memory as `x`.
use std::cell::Cell;
pub fn f(o: Option<&u32>, c: &Cell<u32>) -> Option<u32> {
    o.map(|x| { let y = *x; c.set(40); y })
}
fn main() {}
