pub struct Array([u8; 4]);

impl Array {
    fn as_mut_slice(&mut self) -> &mut [u8] { &mut self.0[1..] }
}

pub unsafe fn f(a: &mut Array, i: usize) -> &mut u8 {
    let slice: &mut [u8] = &mut a.0; // The original calls its own as_mut_slice
    unsafe { slice.get_unchecked_mut(i) }
}

fn main() { println!("{}", unsafe { f(&mut Array([0; 4]), 0) }); }
