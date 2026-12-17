use std::ptr::NonNull;

pub unsafe fn shared<'a, T>(p: NonNull<T>, q: NonNull<T>) -> Option<&'a T> {
    unsafe { Some({p}.as_ref()) }
}

pub unsafe fn mutable<'a, T>(p: NonNull<T>, q: NonNull<T>) -> Option<&'a mut T> {
    unsafe { Some({p}.as_mut()) }
}

fn main() {}
