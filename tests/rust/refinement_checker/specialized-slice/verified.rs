// Without a --cfg, this is an honest version of orig.rs. Each --cfg makes one thing wrong.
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

    unsafe fn key_area_mut__VeriFast_specialized_RangeTo(&mut self, index: std::ops::RangeTo<usize>) -> &mut [MaybeUninit<K>] {
        unsafe {
            let slice: &mut [MaybeUninit<K>] = &mut self.keys;
            #[cfg(body_shorter)]
            let index = ..index.end - 1;
            let res = slice.get_unchecked_mut(index);
            #[cfg(returns_shorter)]
            let res = res.get_unchecked_mut(1..);
            #[cfg(returns_rest)]
            let [_, res @ ..] = res else { std::hint::unreachable_unchecked() };
            #[cfg(returns_longer)]
            let res = std::slice::from_raw_parts_mut(res.as_mut_ptr(), res.len() + 1);
            #[cfg(returns_all)]
            let res: &mut [MaybeUninit<K>] = &mut self.keys;
            #[cfg(returns_array)]
            let res: &mut [MaybeUninit<K>] = &mut *(res as *mut [MaybeUninit<K>] as *mut [MaybeUninit<K>; 2]);
            res
        }
    }

    unsafe fn key_area_mut__VeriFast_specialized_Range(&mut self, index: std::ops::Range<usize>) -> &mut [MaybeUninit<K>] {
        unsafe {
            let slice: &mut [MaybeUninit<K>] = &mut self.keys;
            #[cfg(body_swapped)]
            let index = index.end..index.start;
            #[cfg(body_start)]
            let index = 0..index.end;
            slice.get_unchecked_mut(index)
        }
    }

    unsafe fn key_area_mut__VeriFast_specialized_RangeToInclusive(&mut self, index: std::ops::RangeToInclusive<usize>) -> &mut [MaybeUninit<K>] {
        unsafe { self.keys.as_mut_slice().get_unchecked_mut(index) }
    }

    pub unsafe fn first(&mut self, n: usize, m: usize) -> &mut [MaybeUninit<K>] {
        #[cfg(other_length)]
        return unsafe { self.key_area_mut__VeriFast_specialized_RangeTo(..m) };
        #[cfg(range_to_inclusive)]
        return unsafe { self.key_area_mut__VeriFast_specialized_RangeToInclusive(..=n) };
        #[cfg(range_from_0)]
        return unsafe { self.key_area_mut__VeriFast_specialized_Range(0..n) };
        unsafe { self.key_area_mut__VeriFast_specialized_RangeTo(..n) }
    }

    pub unsafe fn part(&mut self, a: usize, b: usize) -> &mut [MaybeUninit<K>] {
        #[cfg(swapped)]
        return unsafe { self.key_area_mut__VeriFast_specialized_Range(b..a) };
        #[cfg(range_to)]
        return unsafe { self.key_area_mut__VeriFast_specialized_RangeTo(..b) };
        unsafe { self.key_area_mut__VeriFast_specialized_Range(a..b) }
    }
}

fn main() {}
