// Undefined behavior, also in Tree Borrows: the write through `p` ends the reference that as_mut_slice was given
use std::cell::Cell;

pub unsafe fn f(p: *mut [Cell<u8>; 1], new: Cell<u8>) {
    unsafe {
        let slice = (*p).as_mut_slice();
        (*p)[0].set(5);
        *slice.get_unchecked_mut(0) = new;
    }
}

fn main() { unsafe { f(&mut [Cell::new(1)], Cell::new(6)); } }
