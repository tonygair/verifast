// s is invalidated by the write through p, so reborrowing it afterwards is undefined behavior. The other version does not do
// that: a reborrow in the original must have a counterpart.
pub unsafe fn f(p: *mut u8) {
    let s = unsafe { &*p };
    unsafe { *p = 1; }
    let _r = &*s;
}

fn main() {}
