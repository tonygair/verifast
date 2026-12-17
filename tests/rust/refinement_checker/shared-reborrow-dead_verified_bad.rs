pub unsafe fn f(p: *mut u8) {
    let s = unsafe { &*p };
    unsafe { *p = 1; }
}

fn main() {}
