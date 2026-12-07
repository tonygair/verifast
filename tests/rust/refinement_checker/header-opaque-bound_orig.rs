#![allow(warnings)]
pub trait Get { fn get(&self) -> u64; }
pub struct P(*const u64);
impl Get for P { fn get(&self) -> u64 { unsafe { *self.0 } } }
pub fn f<'a>(x: &'a u64) -> impl Get + 'static + use<'a> { let p = P(x as *const u64); p }
fn main() {}
