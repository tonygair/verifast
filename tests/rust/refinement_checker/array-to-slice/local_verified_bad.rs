pub unsafe fn f() {
    let mut a = [0usize; 1];
    let mut i = 0usize;
    let p = &raw mut i as *mut [usize; 1];
    unsafe {
        let slice: &mut [usize] = &mut *p;
        *slice.get_unchecked_mut(i) = 1;
    }
    a[0] = i;
}

fn main() { unsafe { f(); } }
