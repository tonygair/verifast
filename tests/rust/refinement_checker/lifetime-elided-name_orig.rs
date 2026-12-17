#![allow(warnings)]
pub fn f<'__5>(x: &'__5 u64, y: &u64) -> &'__5 u64 { let p = y as *const u64; unsafe { &*p } }
