use std::ptr::NonNull;

pub unsafe fn shared<'a, T>(p: NonNull<T>, q: NonNull<T>) -> Option<&'a T> {
    // NonNull::as_ref and NonNull::as_mut are inlined, so the dereference can be written out.
    let r = unsafe { &*p.as_ptr().cast_const() };
    Some(r)
}

pub unsafe fn mutable<'a, T>(p: NonNull<T>, q: NonNull<T>) -> Option<&'a mut T> {
    let mut tmp = p;
    let tmp_ref = &mut tmp;
    let r = unsafe { &mut *(*tmp_ref).as_ptr() };
    Some(r)
}

fn main() {}
