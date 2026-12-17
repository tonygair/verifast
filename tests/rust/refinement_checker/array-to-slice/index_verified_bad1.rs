// In Stacked Borrows, this is undefined behavior, and index_orig.rs is not. So it must not refine index_orig.rs either.
pub unsafe fn f(p: *mut [usize; 4]) {
    unsafe { *(*p).get_unchecked_mut((*p)[0]) = 1; }
}

fn main() { unsafe { f(&mut [0; 4]); } }
