unsafe fn view<'a, Output: ?Sized>(p: *mut Output) -> &'a mut Output { unsafe { &mut *p } }

fn take<T>(x: T) { std::mem::forget(x) }

fn take__VeriFast_specialized(x: *mut [u8]) { std::mem::forget(x) } // Not supported

pub unsafe fn f(s: *mut str, r: *mut [&'static u8], i: *mut [*mut [u8]], b: Box<[u8]>, p: *mut [u8]) {
    unsafe { view(s); }
    unsafe { view(r); }
    unsafe { view(i); }
    take(b);
    take__VeriFast_specialized(p);
}

fn main() {}
