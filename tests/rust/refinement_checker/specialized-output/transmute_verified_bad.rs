fn print(n: usize) { println!("{}", n); }

fn view<T, Output>(p: &mut [u64; 4]) -> &mut Output {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<Output>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut Output) }
}

fn view__VeriFast_specialized<T>(p: &mut [u64; 4]) -> &mut u16 {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<u16>());
    // A reference to another type, returned as a `&mut u16`
    unsafe { std::mem::transmute::<&mut u32, &mut u16>(&mut *(p as *mut [u64; 4] as *mut u32)) }
}

pub fn f(p: &mut [u64; 4]) {
    view__VeriFast_specialized::<u8>(p);
    view::<u8, u32>(p);
}

fn main() { f(&mut [0; 4]); }
