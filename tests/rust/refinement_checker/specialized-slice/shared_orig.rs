unsafe fn view<'a, Output: ?Sized>(p: *mut Output) -> &'a mut Output { unsafe { &mut *p } }

unsafe fn view_shared<'a, Output: ?Sized>(p: *mut Output) -> &'a Output { unsafe { &*p } }

pub unsafe fn f(p: *mut [u16]) {
    unsafe { view(p); }
    unsafe { view_shared(p); }
}

fn main() {}
