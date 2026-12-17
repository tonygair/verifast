#![allow(warnings)]
pub fn f<'a, 'b>(x: &'a u64, y: &'b u64) -> &'b u64 where 'b: 'a { let p = x as *const u64; unsafe { &*p } }
