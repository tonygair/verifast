#![allow(warnings)]
// The names of lifetimes do not matter, only their positions do. (Except in `'b: 'a`, where other names are refused too.)
pub trait Get { fn get(&self) -> u64; }
pub trait Make { type Item; }
pub struct P(*const u64);
pub struct M(*const u64);
impl Get for P { fn get(&self) -> u64 { 1 } }
impl Make for M { type Item = P; }
pub struct R<'a>(pub &'a u64);
pub fn outlives<'a, 'b>(x: &'a u64, y: &'b u64) -> &'a u64 where 'b: 'a { let r = y; r }
pub fn hrtb<'c, F: for<'y> FnMut(&'y u64, &'c u64)>(w: &'c u64, mut g: F) { let v = w; g(v, w) }
pub fn fn_ptr<'c>(w: &'c u64, g: for<'y> fn(&'y u64, &'c u64)) { let v = w; g(v, w) }
pub fn elided(x: &u64, y: &u64) -> u64 { let r = *y; r }
pub fn nested<'a, 'b>(x: &'a u64, y: &'b u64) -> impl Make<Item = impl Get + use<'b>> + use<'a, 'b> { let m = M(x as *const u64); m }
impl<'a> R<'a> { pub fn early(&self, g: fn() -> &'a u64) -> fn() -> &'a u64 { let r = g; r } }
fn main() {}
