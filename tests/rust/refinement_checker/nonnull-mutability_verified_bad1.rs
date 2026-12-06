use std::ptr::NonNull;
pub unsafe fn r<'a>(p: NonNull<u8>) -> &'a u8 { let mut p = p; let x = unsafe { p.as_mut() }; x }
pub unsafe fn m<'a>(p: NonNull<u8>) -> &'a mut u8 { let mut p = p; unsafe { p.as_mut() } }
fn main() {}
