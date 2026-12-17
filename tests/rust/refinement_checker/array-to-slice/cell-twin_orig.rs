use std::cell::Cell;

pub unsafe fn f(p: *mut [Cell<u8>; 1], new: Cell<u8>) {
    unsafe {
        (*p)[0].set(5);
        let slice = (*p).as_mut_slice();
        *slice.get_unchecked_mut(0) = new;
    }
}

fn main() { unsafe { f(&mut [Cell::new(1)], Cell::new(6)); } }
