#![allow(warnings)]
pub trait Tr { fn id(&self) -> u32; }
impl Tr for *mut u8 { fn id(&self) -> u32 { 1 } }
impl Tr for *const u8 { fn id(&self) -> u32 { 2 } }
fn f<R>(_r: R, a: impl Tr, b: impl Tr) -> u32 { a.id() * 10 + b.id() }
fn f__VeriFast_specialized(_r: usize, a: impl Tr, b: impl Tr) -> u32 { a.id() * 10 + b.id() }
pub fn go(p: *mut u8) -> u32 { let q = unsafe { &raw const *p }; f__VeriFast_specialized(0usize, p, q) }
fn main() { println!("{}", go(&mut 0)); }
