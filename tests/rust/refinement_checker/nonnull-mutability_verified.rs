use std::ptr::NonNull;
pub unsafe fn r<'a>(p: NonNull<u8>) -> &'a u8 { let x = unsafe { &*p.as_ptr().cast_const() }; x }
pub unsafe fn m<'a>(p: NonNull<u8>) -> &'a mut u8 { let mut p = p; unsafe { p.as_mut() } }
fn main() {}
