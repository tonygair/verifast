#![allow(warnings)]
const fn none<T: Copy>() -> Option<T> { None }
const fn size<T: Copy>(_: &Option<T>) -> usize { std::mem::size_of::<T>() }
pub const N: usize = { let v = none(); let c = || { let _: Option<u64> = v; }; size(&v) };
