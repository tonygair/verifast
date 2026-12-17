pub trait Tr: Sync { fn m(&self) -> u8; } pub struct A; pub struct B;
impl Tr for A { fn m(&self) -> u8 { 1 } } impl Tr for B { fn m(&self) -> u8 { 2 } }
pub fn f() -> &'static [&'static dyn Tr; 1] { const P: &[&dyn Tr; 1] = &[&A]; P }
fn main() { println!("{}", f()[0].m()); }
