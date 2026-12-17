// In edition 2021, rustc and rustc_lexer agree on C strings (G422).
pub const C: &core::ffi::CStr = c"a"; pub const D: &core::ffi::CStr = cr"b";
macro_rules! eat { ($($t:tt)*) => {} }
pub struct P { pub p: *const u8 }
// a
pub fn get(s: P) -> u8 { let p = s.p; let r = unsafe { *p }; r }
