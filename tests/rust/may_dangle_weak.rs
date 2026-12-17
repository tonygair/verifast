// Like alloc's Weak<T>: #[may_dangle] T, only a raw pointer to a T, and nothing that `drop` can reach drops a T. Accepted. Another type in the
// same file, like alloc's Arc<T>, does drop a T; that does not matter for Weak.
#![feature(dropck_eyepatch)]
use std::marker::PhantomData;
use std::ptr::NonNull;

pub struct Inner<T> { n: usize, data: T }

pub struct Weak<T> { p: *mut Inner<T>, q: NonNull<Inner<T>> }

fn is_dangling<T>(p: *const T) -> bool { (p.cast::<()>()).addr() == usize::MAX }

unsafe impl<#[may_dangle] T> Drop for Weak<T> {
    fn drop(&mut self) {
        //@ assume(false);
        if is_dangling(self.q.as_ptr()) { return; }
        let _size = std::mem::size_of::<Inner<T>>();
    }
}

pub struct Arc<T> { p: NonNull<Inner<T>>, marker: PhantomData<Inner<T>> }

unsafe impl<#[may_dangle] T> Drop for Arc<T> {
    fn drop(&mut self) {
        //@ assume(false);
        unsafe { std::ptr::drop_in_place(&mut (*self.p.as_ptr()).data); }
        let _weak = Weak { p: self.p.as_ptr(), q: self.p };
    }
}

fn main() {}
