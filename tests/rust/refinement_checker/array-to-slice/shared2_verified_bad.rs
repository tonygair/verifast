pub unsafe fn f<'a>(a: &'a mut [u8; 4], b: &'a mut [u8; 4], i: usize) -> &'a u8 {
    b[0] = 1;
    let slice: &[u8] = &*a; // What as_slice does. The original calls as_mut_slice.
    unsafe { slice.get_unchecked(i) }
}

fn main() { println!("{}", unsafe { f(&mut [0; 4], &mut [0; 4], 0) }); }
