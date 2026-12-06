// `ptr::eq` here is this crate's own, and drops a T. It must not be taken for core's, which is known to be harmless.
#![feature(dropck_eyepatch)]

mod ptr {
    pub fn eq<T>(p: *mut T, _q: *mut T) -> bool {
        //@ assume(false);
        unsafe { std::ptr::drop_in_place(p); }
        true
    }
}

pub struct S<T> { p: *mut T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) { //~should_fail
        //@ assume(false);
        ptr::eq(self.p, self.p);
    }
}

fn main() {}
