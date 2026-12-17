// The use of the array comes after the coercion
pub unsafe fn f(p: *mut [u8; 4]) {
    unsafe {
        let slice: &mut [u8] = &mut *p;
        (*p)[0] = 1;
        slice.get_unchecked_mut(0);
    }
}

fn main() { unsafe { f(&mut [0; 4]); } }
