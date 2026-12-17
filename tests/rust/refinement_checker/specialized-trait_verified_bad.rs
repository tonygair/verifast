trait Tr { fn f<R>(&self, _r: R) -> u8 { 1 }
  fn f__VeriFast_specialized(&self, _r: u8) -> u8 { 1 } }
struct X;
impl Tr for X { fn f<R>(&self, _r: R) -> u8 { 2 } }
fn b(x: &X) -> u8 { x.f__VeriFast_specialized(0u8) } // The one in Tr, though X has its own f
fn main() { println!("{}", b(&X)); }
