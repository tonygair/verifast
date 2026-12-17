// S<T> does not own a T, and `drop` hands its pointer, as a `*mut u8`, to a helper that is not told about T. But the fn pointer that the helper
// calls can know the type, and drop the T, whose destructor can read through a lifetime that is over.
#![feature(dropck_eyepatch)]

static F: unsafe fn(*mut u8) = nothing;
unsafe fn nothing(_p: *mut u8)
//@ req true;
//@ ens true;
{}

fn call_it(p: *mut u8) {
    //@ assume(false);
    let f = F;
    unsafe { f(p) }
}

pub struct S<T> { p: *mut T }

unsafe impl<#[may_dangle] T> Drop for S<T> {
    fn drop(&mut self) { //~should_fail
        //@ assume(false);
        call_it(self.p as *mut u8)
    }
}

fn main() {}
