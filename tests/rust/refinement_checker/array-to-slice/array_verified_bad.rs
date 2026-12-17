pub unsafe fn f<'a>(a: &'a mut [u8; 4], b: &'a mut [u8; 4], i: usize) -> &'a mut u8 {
    b[0] = 1;
    let slice: &mut [u8] = &mut *b; // Another array
    unsafe { slice.get_unchecked_mut(i) }
}

fn main() { println!("{}", unsafe { f(&mut [0; 4], &mut [0; 4], 0) }); }
