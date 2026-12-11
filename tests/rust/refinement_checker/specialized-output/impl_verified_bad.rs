fn print(n: usize) { println!("{}", n); }

struct S<T>(T);
impl S<u8> {
    fn get<Output>(p: &mut [u64; 4]) -> &mut Output { print(8); unsafe { &mut *(p as *mut [u64; 4] as *mut Output) } }
}
impl S<u16> {
    fn get<Output>(p: &mut [u64; 4]) -> &mut Output { print(16); unsafe { &mut *(p as *mut [u64; 4] as *mut Output) } }
    fn get__VeriFast_specialized(p: &mut [u64; 4]) -> &mut u32 { print(16); unsafe { &mut *(p as *mut [u64; 4] as *mut u32) } }
}

pub fn f(p: &mut [u64; 4]) {
    S::<u16>::get__VeriFast_specialized(p); // The copy of the `get` in the other impl
}

fn main() { f(&mut [0; 4]); }
