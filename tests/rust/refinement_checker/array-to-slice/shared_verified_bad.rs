pub unsafe fn f(a: &mut [u8; 4], i: usize) -> *const u8 {
    let slice: &mut [u8] = &mut *a; // The original calls as_slice, not as_mut_slice
    unsafe { slice.get_unchecked(i) }
}

fn main() { unsafe { f(&mut [0; 4], 0); } }
