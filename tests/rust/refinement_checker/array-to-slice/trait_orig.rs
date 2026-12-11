trait AsMutSlice { fn as_mut_slice(&mut self) -> &mut [u8]; }
impl AsMutSlice for [u8; 4] { fn as_mut_slice(&mut self) -> &mut [u8] { &mut self[1..] } }

pub unsafe fn f(a: &mut [u8; 4], i: usize) -> &mut u8 { unsafe { AsMutSlice::as_mut_slice(&mut *a).get_unchecked_mut(i) } }

fn main() { println!("{}", unsafe { f(&mut [0; 4], 0) }); }
