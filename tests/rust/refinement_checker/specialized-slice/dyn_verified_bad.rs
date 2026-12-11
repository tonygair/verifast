unsafe fn view<'a, Output: ?Sized>(p: *mut Output) -> &'a mut Output { unsafe { &mut *p } }

unsafe fn view__VeriFast_specialized<'a>(p: *mut (dyn Send + 'static)) -> &'a mut (dyn Send + 'static) { unsafe { &mut *p } } // Not supported

pub unsafe fn f(p: *mut (dyn Send + 'static)) { unsafe { view__VeriFast_specialized(p); } }

fn main() {}
