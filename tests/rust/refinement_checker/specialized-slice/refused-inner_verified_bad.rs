unsafe fn view<'a, Output: ?Sized>(p: *mut Output) -> &'a mut Output { unsafe { &mut *p } }

unsafe fn view__VeriFast_specialized<'a>(p: *mut [*mut [u8]]) -> &'a mut [*mut [u8]] { unsafe { &mut *p } } // Not supported

fn take<T>(x: T) { std::mem::forget(x) }

pub unsafe fn f(s: *mut str, r: *mut [&'static u8], i: *mut [*mut [u8]], b: Box<[u8]>, p: *mut [u8]) {
    unsafe { view(s); }
    unsafe { view(r); }
    unsafe { view__VeriFast_specialized(i); }
    take(b);
    take(p);
}

fn main() {}
