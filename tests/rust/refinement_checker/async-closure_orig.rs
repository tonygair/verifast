#![allow(warnings)]
#![feature(const_async_blocks)]
use std::future::Future;
fn none<T: Copy>() -> Option<T> { None }
fn size<T: Copy>(_: &Option<T>) -> usize { std::mem::size_of::<T>() }
pub static mut S: &mut (dyn Future<Output = usize> + Send + Sync) = &mut async { let v = none(); let c = || { let _: Option<u8> = v; }; size(&v) };
fn main() {}
