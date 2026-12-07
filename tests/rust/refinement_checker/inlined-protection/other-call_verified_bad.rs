pub fn id<F>(f: F) -> F { f }
pub unsafe fn f(o: Option<u32>, p: *mut u32) -> Option<u32> {
    unsafe {
        let r = &*p;
        let _g = id(|x: u32| *r ^ x);
        *p = 40;
        match o { None => None, Some(_) => std::hint::unreachable_unchecked() }
    }
}
fn main() {}
