#![allow(warnings)]
pub fn f<'a, 'b>(x: &'b u64, y: &'b u64) -> &'b u64 { let p = y as *const u64; unsafe { &*p } }
