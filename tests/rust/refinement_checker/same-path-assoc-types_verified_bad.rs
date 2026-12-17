#![allow(warnings)]
trait H { type T; }
struct X;
struct Y;
fn outer() {
    { struct S(u8); impl H for X { type T = S; } }
    { struct S(u64); impl H for Y { type T = S; } }
}
pub fn g() -> usize { std::mem::size_of::<<Y as H>::T>() }
fn main() { println!("{}", g()); }
