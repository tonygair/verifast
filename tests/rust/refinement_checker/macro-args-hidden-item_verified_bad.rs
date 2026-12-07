#![allow(warnings)]
macro_rules! m { ($f:tt ($($i:item)*) $n:ident $p:tt $b:tt) => { $f $n $p $b $($i)* } }
m! { fn (pub const K: u8 = 2;) t () { ; } }
pub fn b() -> u8 { K } fn main() { println!("{}", b()); }
