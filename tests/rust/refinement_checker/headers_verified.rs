#![allow(warnings)]
fn one__VeriFast_wrapper() -> u8 { 1 }
macro_rules! pair { ($f:expr, $g:expr) => { ($f, $g) } }
macro_rules! def { ($($i:item)*) => { $($i)* } }
def! { pub fn in_args() -> u8 { 1 } }
pub const K: (fn(u8) -> u8, fn(u8) -> u8) = pair!((|x| x), |x| x);
pub struct O;
impl O { #[inline] pub(crate) fn m(&self) -> u8 { #[track_caller] fn g() -> u8 { 1 } let r = g(); r } }
fn main() {}
