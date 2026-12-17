// As in cell_orig.rs. The slice goes straight to get_unchecked_mut, but it is used again later.
use std::cell::Cell;

pub unsafe fn f(p: *mut [Cell<u8>; 1], new: Cell<u8>) {
    unsafe {
        let slice = (*p).as_mut_slice();
        slice.get_unchecked_mut(0);
        (*p)[0].set(5);
        *slice.get_unchecked_mut(0) = new;
    }
}

fn main() { unsafe { f(&mut [Cell::new(1)], Cell::new(6)); } }
