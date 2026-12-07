#![allow(warnings)]
pub fn f<'b, 'a>(x: &'b u64, y: &'a u64) -> &'a u64 where 'b: 'a { let p = x as *const u64; unsafe { &*p } }
