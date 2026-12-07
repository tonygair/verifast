pub unsafe fn f(p: *mut u32) -> u32 {
    unsafe {
        let o: Option<&mut u32> = Some(&mut *p);
        *p = 40;
        match o { None => std::hint::unreachable_unchecked(), Some(_) => {} }
        7
    }
}
fn main() {}
