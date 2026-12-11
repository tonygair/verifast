// In Tree Borrows, a new `&mut` to cells that was not given to a call yet allows the write through `p`
use std::cell::Cell;

pub unsafe fn f(p: *mut [Cell<u8>; 1], new: Cell<u8>) {
    unsafe {
        let slice: &mut [Cell<u8>] = &mut *p;
        (*p)[0].set(5);
        *slice.get_unchecked_mut(0) = new;
    }
}

fn main() { unsafe { f(&mut [Cell::new(1)], Cell::new(6)); } }
