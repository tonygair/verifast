// The form of key_area_mut in alloc's btree/node.rs
use std::mem::MaybeUninit;
use std::slice::SliceIndex;

pub struct Node<K> { keys: [MaybeUninit<K>; 11], others: [MaybeUninit<K>; 11] }

impl<K> Node<K> {
    unsafe fn key_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<K>], Output = Output>,
    {
        unsafe { self.keys.as_mut_slice().get_unchecked_mut(index) }
    }

    unsafe fn key_area_mut__VeriFast_specialized_usize(&mut self, index: usize) -> &mut MaybeUninit<K> {
        unsafe {
            let slice: &mut [MaybeUninit<K>] = &mut self.keys;
            slice.get_unchecked_mut(index)
        }
    }

    pub unsafe fn key_mut(&mut self, idx: usize) -> &mut K {
        unsafe { self.key_area_mut__VeriFast_specialized_usize(idx).assume_init_mut() }
    }
}

pub unsafe fn generic<T, const N: usize>(a: &mut [T; N], i: usize) -> &mut T {
    let slice: &mut [T] = &mut *a;
    unsafe { slice.get_unchecked_mut(i) }
}

pub fn whole<T, const N: usize>(a: &mut [T; N]) -> &mut [T] {
    a.as_mut_slice()
}

fn main() {}
