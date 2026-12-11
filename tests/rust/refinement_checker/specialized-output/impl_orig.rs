fn print(n: usize) { println!("{}", n); }

struct S<T>(T);
impl S<u8> {
    fn get<Output>(p: &mut [u64; 4]) -> &mut Output { print(8); unsafe { &mut *(p as *mut [u64; 4] as *mut Output) } }
}
impl S<u16> {
    fn get<Output>(p: &mut [u64; 4]) -> &mut Output { print(16); unsafe { &mut *(p as *mut [u64; 4] as *mut Output) } }
}

pub fn f(p: &mut [u64; 4]) {
    S::<u8>::get::<u32>(p);
}

fn main() { f(&mut [0; 4]); }
