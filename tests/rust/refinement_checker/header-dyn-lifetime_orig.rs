#![allow(warnings)]
pub trait Get { fn get(&self) -> u64; }
impl<'a> Get for &'a u64 { fn get(&self) -> u64 { **self } }
pub fn hide<'a>(b: Box<dyn Get + 'a>) -> Box<dyn Get + 'static> { unsafe { std::mem::transmute(b) } }
fn main() {}
