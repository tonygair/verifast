pub unsafe fn f(p: *mut u32) -> u32 {
    unsafe {
        let r: Result<&u32, u32> = Ok(&*p);
        *p = 40;
        match r { Ok(_) => {} Err(_) => {} }
        7
    }
}
fn main() {}
