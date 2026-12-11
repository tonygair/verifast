pub unsafe fn f(a: &mut [u8; 4], i: usize) -> *const u8 {
    unsafe { a.as_slice().get_unchecked(i) }
}

fn main() { unsafe { f(&mut [0; 4], 0); } }
