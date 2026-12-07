#![allow(warnings)]
pub trait Get { fn get(&self) -> u64; }
pub trait Make { type Item; fn make(&self) -> Self::Item; }
pub struct P(*const u64);
pub struct M(*const u64);
impl Get for P { fn get(&self) -> u64 { unsafe { *self.0 } } }
impl Make for M { type Item = P; fn make(&self) -> P { P(self.0) } }
pub fn f<'a, 'b>(x: &'a u64, y: &'b u64) -> impl use<'a, 'b> + Make<Item = impl Get + use<'a>> { let p = x as *const u64; let m = M(p); m }
