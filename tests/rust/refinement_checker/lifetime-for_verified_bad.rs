#![allow(warnings)]
pub trait Sink<T> { fn put(&mut self, x: T); }
pub fn f<'b, S: for<'a> Sink<&'a u64>>(w: &'b u64, s: &mut S) { let b = Box::new(42u64); let p = &raw const *b; s.put(unsafe { &*p }); }
