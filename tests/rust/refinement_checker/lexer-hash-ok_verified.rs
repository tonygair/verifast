// Attributes and raw strings are not refused (G422).
#![allow(unused)]
macro_rules! eat { ($($t:tt)*) => {} }
eat! { # [a] r#"x"# r##"y"## }

pub struct P { pub p: *const u8 }
pub fn get(s: P) -> u8 { let p = s.p; let r = unsafe { *p }; r }
