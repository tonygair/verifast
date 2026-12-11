// Undefined behavior: the write through `p` ends the reference that is then given to as_mut_slice
pub unsafe fn f(p: *mut [u8; 4]) {
    unsafe {
        <[u8; 4]>::as_mut_slice({ let r = &mut *p; (*p)[0] = 1; r }).get_unchecked_mut(0);
    }
}

fn main() { unsafe { f(&mut [0; 4]); } }
