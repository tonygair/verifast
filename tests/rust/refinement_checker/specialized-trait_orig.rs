trait Tr { fn f<R>(&self, _r: R) -> u8 { 1 }
}
struct X;
impl Tr for X { fn f<R>(&self, _r: R) -> u8 { 2 } }
fn b(x: &X) -> u8 { x.f(0u8) }
fn main() { println!("{}", b(&X)); }
