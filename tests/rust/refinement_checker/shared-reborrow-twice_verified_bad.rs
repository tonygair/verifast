pub unsafe fn f(p: *mut u8, q: &u8) {
    let s = unsafe { &*p };
    unsafe { *p = 1; }
    let _r = &*q;
}

fn main() {}
