#![allow(warnings)]
const fn none<T: Copy>() -> Option<T> { None }
const fn size<T: Copy>(_: &Option<T>) -> isize { std::mem::size_of::<T>() as isize }
pub enum E { A = { let v = none(); let c = || { let _: Option<u64> = v; }; size(&v) } }
pub fn f() -> isize { E::A as isize }
