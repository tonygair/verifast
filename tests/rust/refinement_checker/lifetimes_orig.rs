#![allow(warnings)]
// The names of lifetimes do not matter, only their positions do. (Except in `'b: 'a`, where other names are refused too.)
pub trait Get { fn get(&self) -> u64; }
pub trait Make { type Item; }
pub struct P(*const u64);
pub struct M(*const u64);
impl Get for P { fn get(&self) -> u64 { 1 } }
impl Make for M { type Item = P; }
pub struct R<'a>(pub &'a u64);
pub fn outlives<'a, 'b>(x: &'a u64, y: &'b u64) -> &'a u64 where 'b: 'a { y }
pub fn hrtb<'a, F: for<'x> FnMut(&'x u64, &'a u64)>(w: &'a u64, mut g: F) { g(w, w) }
pub fn fn_ptr<'a>(w: &'a u64, g: for<'x> fn(&'x u64, &'a u64)) { g(w, w) }
pub fn elided(x: &u64, y: &u64) -> u64 { *y }
pub fn nested<'a, 'b>(x: &'a u64, y: &'b u64) -> impl Make<Item = impl Get + use<'b>> + use<'a, 'b> { M(x as *const u64) }
impl<'a> R<'a> { pub fn early(&self, g: fn() -> &'a u64) -> fn() -> &'a u64 { g } }
fn main() {}
