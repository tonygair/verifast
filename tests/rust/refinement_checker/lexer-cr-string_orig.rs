// Before edition 2021, rustc reads the name cr and then a string that ends at the last quote; rustc_lexer reads a raw C string (G422).
macro_rules! eat { ($($t:tt)*) => {} }
eat! { cr"\" /* " }
pub struct P { pub p: *const u8 }
// */
pub fn get(s: P) -> u8 { let p = s.p; unsafe { *p } }
