#![allow(warnings)]
#[repr(C)] pub struct P { x: f32, y: f32 } mod c { extern "C" { pub fn sym(p: ::P) -> f32; } }
#[no_mangle] pub extern "C" fn sym(p: P) -> f32 { p.y }
pub fn b() -> f32 { unsafe { c::sym(P { x: 1.0, y: 2.0 }) } } fn main() { println!("{}", b() == 2.0); }
