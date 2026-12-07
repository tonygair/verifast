// As handle_orig.rs, but self is Unpin. So nothing can be borrowed mutably that self is in, until `at` returns.
use std::marker::PhantomData;
pub struct Handle<N> {
    array: *mut [usize; 4],
    index: usize,
    marker: PhantomData<N>,
}
impl<N: Unpin> Handle<N> {
    pub unsafe fn at(&mut self) -> &mut usize {
        unsafe {
            let array = &mut *self.array;
            array.get_unchecked_mut(self.index)
        }
    }
}
fn main() {
    let mut a = [0; 4];
    let mut handle = Handle::<u8> { array: &raw mut a, index: 3, marker: PhantomData };
    unsafe { *handle.at() = 5 }
}
