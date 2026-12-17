#![allow(warnings)]
pub fn f<'b, F: for<'a> FnMut(&'a u64)>(w: &'b u64, mut g: F) { let b = Box::new(42u64); let p = &raw const *b; g(unsafe { &*p }); }
