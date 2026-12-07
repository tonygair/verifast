#![allow(warnings)]
pub trait Get { fn get(&self) -> u64; }
pub struct P(*const u64);
impl Get for P { fn get(&self) -> u64 { unsafe { *self.0 } } }
impl Iterator for P { type Item = P; fn next(&mut self) -> Option<P> { None } }
pub fn f<'a>(x: &'a u64) -> impl Iterator<Item = impl Get + 'a + use<'a>> + use<'a> { let p = P(x as *const u64); p }
fn main() {}
