unsafe fn view<'a, Output: ?Sized>(p: *mut Output) -> &'a mut Output { unsafe { &mut *p } }

unsafe fn view__VeriFast_specialized<'a>(p: *mut str) -> &'a mut str { unsafe { &mut *p } } // Not supported

fn take<T>(x: T) { std::mem::forget(x) }

pub unsafe fn f(s: *mut str, r: *mut [&'static u8], i: *mut [*mut [u8]], b: Box<[u8]>, p: *mut [u8]) {
    unsafe { view__VeriFast_specialized(s); }
    unsafe { view(r); }
    unsafe { view(i); }
    take(b);
    take(p);
}

fn main() {}
