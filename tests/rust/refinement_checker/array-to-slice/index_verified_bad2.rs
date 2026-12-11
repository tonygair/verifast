pub unsafe fn f(p: *mut [usize; 4]) {
    unsafe {
        let slice: &mut [usize] = &mut *p;
        *slice.get_unchecked_mut((*p)[0]) = 1;
    }
}

fn main() { unsafe { f(&mut [0; 4]); } }
