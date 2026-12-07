#![allow(warnings)]
use std::marker::PhantomData;
pub struct H<T>(*const u64, PhantomData<T>);
impl<'a> H<fn() -> &'a u64> { pub fn get(&self) -> &'a u64 { unsafe { &*self.0 } } }
pub struct R<'a>(pub &'a u64);
impl<'a> R<'a> { pub fn f(&self) -> H<fn() -> &'a u64> { let p = self.0 as *const u64; let h = H(p, PhantomData); h } }
