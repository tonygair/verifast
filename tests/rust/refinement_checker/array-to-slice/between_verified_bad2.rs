// The use of the array comes before the borrow
pub unsafe fn f(p: *mut [u8; 4]) {
    unsafe {
        (*p)[0] = 1;
        let slice: &mut [u8] = &mut *p;
        slice.get_unchecked_mut(0);
    }
}

fn main() { unsafe { f(&mut [0; 4]); } }
