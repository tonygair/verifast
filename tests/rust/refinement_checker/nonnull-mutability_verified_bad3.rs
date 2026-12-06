use std::ptr::NonNull;
pub unsafe fn r<'a>(p: NonNull<u8>) -> &'a u8 { unsafe { p.as_ref() } }
pub unsafe fn m<'a>(p: NonNull<u8>) -> &'a mut u8 { let x = unsafe { p.as_ref() }; unsafe { &mut *(&raw const *x as *mut u8) } }
fn main() {}
