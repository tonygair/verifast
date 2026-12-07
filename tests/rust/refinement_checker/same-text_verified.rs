#![allow(warnings)]
// The first fn has more lines in the other crate, so all that follows is at other positions there. That does not matter.
pub fn first() -> u8 {
    let r = 1;
    r
}
unsafe fn only_called(x: u8) -> u8 { x }
macro_rules! k { ($e:expr) => { (|| -> u8 { $e }) } }
static TABLE: [fn(u8) -> u8; 2] = [|x| x, id];
const TEXT: &[&str] = &["{closure@a", "alloc1"];
fn id(x: u8) -> u8 { x }
pub fn with_closures(v: &[u8]) -> usize { v.iter().map(|x| TABLE[0](*x)).filter(|x| *x > k!(2)()).count() + TEXT.len() }
pub fn with_consts() -> &'static [u8; 2] { const N: usize = 2; static S: [u8; N] = [1; N]; &S }
pub fn with_promoted() -> &'static (u8, &'static str) { &(1, "x") }
pub fn with_call() -> u8 { unsafe { only_called(1) } }
pub fn other_use() -> fn() -> u8 { let r: fn() -> u8 = k!(1); r }
fn main() {}
