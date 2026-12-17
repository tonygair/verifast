fn print(n: usize) { println!("{}", n); }

fn view<T, Output>(p: &mut [u64; 4]) -> &mut Output {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<Output>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut Output) }
}

pub fn f(p: &mut [u64; 4]) {
    view::<u8, u16>(p);
    view::<u8, u32>(p);
}

fn main() { f(&mut [0; 4]); }
