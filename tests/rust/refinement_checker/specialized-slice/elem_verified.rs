// Without a --cfg, this is an honest version of elem_orig.rs. Each --cfg makes one thing wrong.
#![allow(unexpected_cfgs, unused)]
fn print(n: usize) { println!("{}", n); }

unsafe fn view<'a, T, Output: ?Sized>(p: *mut Output) -> &'a mut Output {
    print(std::mem::size_of::<T>());
    unsafe { &mut *p }
}

// For a slice of the fn's other type parameter
unsafe fn view__VeriFast_specialized_T<'a, T>(p: *mut [T]) -> &'a mut [T] {
    print(std::mem::size_of::<T>());
    unsafe { &mut *p }
}

unsafe fn view__VeriFast_specialized_u16<'a, T>(p: *mut [u16]) -> &'a mut [u16] {
    print(std::mem::size_of::<T>());
    unsafe { &mut *p }
}

unsafe fn view__VeriFast_specialized_u8<'a, T>(p: *mut [u8]) -> &'a mut [u8] {
    print(std::mem::size_of::<T>());
    unsafe { &mut *p }
}

unsafe fn view__VeriFast_specialized_array<'a, T>(p: *mut [u16; 4]) -> &'a mut [u16; 4] {
    print(std::mem::size_of::<T>());
    unsafe { &mut *p }
}

pub unsafe fn f<T>(p: *mut [u16], q: *mut [u8], a: *mut [u16; 4], t: *mut [T]) {
    unsafe {
        print(std::mem::size_of_val(view__VeriFast_specialized_T::<u16>(p)));
        #[cfg(not(u16_for_t))]
        view__VeriFast_specialized_T::<T>(t);
        #[cfg(u16_for_t)]
        view__VeriFast_specialized_u16::<T>(p);
        #[cfg(not(any(u8_for_u16, t_for_u16, array_for_slice)))]
        view__VeriFast_specialized_u16::<u8>(p);
        #[cfg(u8_for_u16)]
        view__VeriFast_specialized_u8::<u8>(q);
        #[cfg(t_for_u16)]
        view__VeriFast_specialized_T::<u8>(q);
        #[cfg(array_for_slice)]
        view__VeriFast_specialized_array::<u8>(a);
    }
}

fn main() { unsafe { f(&mut [0u16; 4], &mut [0u8; 4], &mut [0u16; 4], &mut [0u32; 4]) } }
