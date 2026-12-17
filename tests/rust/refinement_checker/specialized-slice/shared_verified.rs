unsafe fn view<'a, Output: ?Sized>(p: *mut Output) -> &'a mut Output { unsafe { &mut *p } }

unsafe fn view__VeriFast_specialized<'a>(p: *mut [u16]) -> &'a mut [u16] { unsafe { &mut *p } }

unsafe fn view_shared<'a, Output: ?Sized>(p: *mut Output) -> &'a Output { unsafe { &*p } }

unsafe fn view_shared__VeriFast_specialized<'a>(p: *mut [u16]) -> &'a [u16] { unsafe { &*p } }

pub unsafe fn f(p: *mut [u16]) {
    unsafe { view__VeriFast_specialized(p); }
    unsafe { view_shared__VeriFast_specialized(p); }
}

fn main() {}
