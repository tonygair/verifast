// The index is read through `&mut self` between the borrow and the call. main puts the handle in the array that it points to. N is not Unpin, so Stacked
// Borrows does not protect self while `at` runs, and the read ends the slice instead: undefined behavior at the call.
use std::marker::{PhantomData, PhantomPinned};
pub struct Handle<N> {
    array: *mut [usize; 4],
    index: usize,
    marker: PhantomData<N>,
}
impl<N> Handle<N> {
    pub unsafe fn at(&mut self) -> &mut usize {
        unsafe {
            let array = &mut *self.array;
            array.get_unchecked_mut(self.index)
        }
    }
}
fn main() {
    let mut a = [0; 4];
    let array = &raw mut a;
    let handle = array as *mut Handle<PhantomPinned>;
    unsafe {
        handle.write(Handle { array, index: 3, marker: PhantomData });
        *(*handle).at() = 5;
    }
}
