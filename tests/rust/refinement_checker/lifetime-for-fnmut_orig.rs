#![allow(warnings)]
pub fn f<'a, F: for<'x> FnMut(&'a u64)>(w: &'a u64, mut g: F) { let b = Box::new(42u64); let p = &raw const *b; g(unsafe { &*p }); }
