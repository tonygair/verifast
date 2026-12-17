#![allow(warnings)]
pub trait Sink<T> { fn put(&mut self, x: *const u64); }
pub fn f<'a, S: Sink<fn() -> &'a u64>>(x: &'a u64, s: &mut S) where 'a: 'a { let p = x as *const u64; s.put(p); }
