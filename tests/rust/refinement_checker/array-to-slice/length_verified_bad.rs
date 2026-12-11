pub unsafe fn f<const N: usize, const M: usize>(p: *mut u8, i: usize) -> *mut u8 {
    unsafe {
        let slice: &mut [u8] = &mut *(p as *mut [u8; M]); // The same address, but another length
        slice.get_unchecked_mut(i)
    }
}

fn main() { unsafe { f::<4, 3>(&mut [0u8; 4] as *mut [u8; 4] as *mut u8, 0); } }
