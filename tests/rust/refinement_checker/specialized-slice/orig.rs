// The form of key_area_mut in alloc's btree/node.rs, with ranges
#![allow(unexpected_cfgs, unused, unreachable_code)]
use std::mem::MaybeUninit;
use std::slice::SliceIndex;

pub struct Node<K> { keys: [MaybeUninit<K>; 11] }

impl<K> Node<K> {
    unsafe fn key_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<K>], Output = Output>,
    {
        unsafe { self.keys.as_mut_slice().get_unchecked_mut(index) }
    }

    pub unsafe fn first(&mut self, n: usize, m: usize) -> &mut [MaybeUninit<K>] {
        unsafe { self.key_area_mut(..n) }
    }

    pub unsafe fn part(&mut self, a: usize, b: usize) -> &mut [MaybeUninit<K>] {
        unsafe { self.key_area_mut(a..b) }
    }
}

fn main() {}
