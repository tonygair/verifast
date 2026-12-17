// Before edition 2024, rustc reads # and then the string "/*"; rustc_lexer reads #" as one token, and then a comment.
macro_rules! eat { ($($t:tt)*) => {} }
eat! { #"/*" }
pub struct P { pub p: *const u8 }
// */
pub fn get(s: P) -> u8 { let p = s.p; unsafe { *p } }
