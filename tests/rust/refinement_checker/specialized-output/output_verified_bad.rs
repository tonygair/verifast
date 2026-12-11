fn print(n: usize) { println!("{}", n); }

fn view<T, Output>(p: &mut [u64; 4]) -> &mut Output {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<Output>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut Output) }
}

fn view__VeriFast_specialized<T>(p: &mut [u64; 4]) -> &mut u64 {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<u64>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut u64) }
}

pub fn f(p: &mut [u64; 4]) {
    view__VeriFast_specialized::<u8>(p); // The original calls view::<u8, u16>
    view::<u8, u32>(p);
}

fn main() { f(&mut [0; 4]); }
