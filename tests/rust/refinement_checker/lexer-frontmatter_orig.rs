---
/*
---
// Frontmatter is refused (G423): without it, the comment sign in there would hide all the code up to the sign at the end.
#![feature(frontmatter)]
pub struct P { pub p: *const u8 }
// */
pub fn get(s: P) -> u8 { let p = s.p; unsafe { *p } }
