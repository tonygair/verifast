#![allow(warnings)]
pub trait Get { fn get(&self) -> u64; }
pub struct P(*const u64);
impl Get for P { fn get(&self) -> u64 { unsafe { *self.0 } } }
pub fn f<'a>(x: &'a u64) -> impl Get + 'a + use<'a> { let p = P(x as *const u64); let q = p; q }
fn main() {}
