// As in cell_orig.rs. The slice goes straight to a call, but that is one of an intrinsic.
use std::cell::Cell;

pub unsafe fn f(p: *mut [Cell<u8>; 1]) {
    unsafe {
        let slice: *mut [Cell<u8>] = std::mem::transmute((*p).as_mut_slice());
        (*p)[0].set(5);
        *(&mut *slice).get_unchecked_mut(0) = Cell::new(6);
    }
}

fn main() { unsafe { f(&mut [Cell::new(1)]); } }
