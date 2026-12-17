unsafe fn view<'a, Output: ?Sized>(p: *mut Output) -> &'a mut Output { unsafe { &mut *p } }

pub unsafe fn f(p: *mut (dyn Send + 'static)) { unsafe { view(p); } }

fn main() {}
