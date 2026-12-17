// The index is read through `p` between the two calls
pub unsafe fn f(p: *mut [usize; 4]) {
    unsafe { *(*p).as_mut_slice().get_unchecked_mut((*p)[0]) = 1; }
}

fn main() { unsafe { f(&mut [0; 4]); } }
