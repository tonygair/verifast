fn print(n: usize) { println!("{}", n); }

fn view<T, Output>(p: &mut [u64; 4]) -> &mut Output {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<Output>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut Output) }
}

fn view__VeriFast_specialized<T>(p: &mut [u64; 4]) -> &mut T {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<T>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut T) }
}

pub fn f(p: &mut [u64; 4]) {
    view__VeriFast_specialized::<u8>(p); // This is view::<u8, u8>
    view::<u8, u32>(p);
}

fn main() { f(&mut [0; 4]); }
