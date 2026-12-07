#![allow(warnings)]
pub trait Get { fn get(&self) -> u64; }
pub struct P(*const u64);
impl Get for P { fn get(&self) -> u64 { unsafe { *self.0 } } }
impl Iterator for P { type Item = P; fn next(&mut self) -> Option<P> { None } }
pub fn f<'a>(x: &'a u64) -> impl Iterator<Item = impl Get + 'static + use<'a>> + use<'a> { P(x as *const u64) }
fn main() {}
