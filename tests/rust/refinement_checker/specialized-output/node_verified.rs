// The form of key_mut and push in alloc's btree/node.rs
use std::mem::MaybeUninit;
use std::slice::SliceIndex;

pub struct Node<K, V> { len: u16, keys: [MaybeUninit<K>; 11], vals: [MaybeUninit<V>; 11] }

impl<K, V> Node<K, V> {
    unsafe fn key_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<K>], Output = Output>,
    {
        unsafe { self.keys.as_mut_slice().get_unchecked_mut(index) }
    }

    unsafe fn key_area_mut__VeriFast_specialized_usize(&mut self, index: usize) -> &mut MaybeUninit<K> {
        unsafe { self.keys.as_mut_slice().get_unchecked_mut(index) }
    }

    unsafe fn val_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<V>], Output = Output>,
    {
        unsafe { self.vals.as_mut_slice().get_unchecked_mut(index) }
    }

    unsafe fn val_area_mut__VeriFast_specialized_usize(&mut self, index: usize) -> &mut MaybeUninit<V> {
        unsafe { self.vals.as_mut_slice().get_unchecked_mut(index) }
    }

    pub unsafe fn key_mut(&mut self, idx: usize) -> &mut K {
        unsafe {
            let area = self.key_area_mut__VeriFast_specialized_usize(idx);
            area.assume_init_mut()
        }
    }

    pub unsafe fn push(&mut self, key: K, val: V) {
        let idx = usize::from(self.len);
        assert!(idx < 11);
        self.len += 1;
        unsafe {
            let key_area = self.key_area_mut__VeriFast_specialized_usize(idx);
            key_area.write(key);
            let val_area = self.val_area_mut__VeriFast_specialized_usize(idx);
            val_area.write(val);
        }
    }

    pub unsafe fn keys_mut(&mut self, len: usize) -> &mut [MaybeUninit<K>] {
        unsafe { self.key_area_mut(..len) }
    }
}

fn main() {}
