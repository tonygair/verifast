// As in shared-reborrow-dead, with a reborrow of another pointer in the place of the missing one.
pub unsafe fn f(p: *mut u8, q: &u8) {
    let s = unsafe { &*p };
    unsafe { *p = 1; }
    let _r = &*s;
}

fn main() {}
