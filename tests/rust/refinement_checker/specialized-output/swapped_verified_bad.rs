fn print(n: usize) { println!("{}", n); }

fn view<T, Output>(p: &mut [u64; 4]) -> &mut Output {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<Output>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut Output) }
}

fn view__VeriFast_specialized_u16<T>(p: &mut [u64; 4]) -> &mut u16 {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<u16>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut u16) }
}

fn view__VeriFast_specialized_u32<T>(p: &mut [u64; 4]) -> &mut u32 {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<u32>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut u32) }
}

pub fn f(p: &mut [u64; 4]) {
    view__VeriFast_specialized_u32::<u8>(p); // The two calls are swapped
    view__VeriFast_specialized_u16::<u8>(p);
}

fn main() { f(&mut [0; 4]); }
