fn print(n: usize) { println!("{}", n); }

trait Index { type Output; fn offset(self) -> usize; }
struct A(usize);
impl Index for A { type Output = u8; fn offset(self) -> usize { self.0 } }

fn at<I: Index<Output = Output>, Output>(p: &mut [u64; 4], index: I) -> &mut Output {
    let offset = index.offset();
    print(offset);
    unsafe { &mut *((p as *mut [u64; 4] as *mut u64).add(offset) as *mut Output) }
}

fn at__VeriFast_specialized(p: &mut [u64; 4], index: A) -> &mut u8 {
    let offset = index.offset();
    print(offset);
    unsafe { &mut *((p as *mut [u64; 4] as *mut u64).add(offset) as *mut u8) }
}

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

fn view__VeriFast_specialized_T<T>(p: &mut [u64; 4]) -> &mut T {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<T>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut T) }
}

struct S<T>(T);
impl S<u8> {
    fn get<Output>(p: &[u64; 4]) -> &Output { print(8); unsafe { &*(p as *const [u64; 4] as *const Output) } }
    fn get__VeriFast_specialized(p: &[u64; 4]) -> &u16 { print(8); unsafe { &*(p as *const [u64; 4] as *const u16) } }
}
impl S<u16> {
    fn get<Output>(p: &[u64; 4]) -> &Output { print(16); unsafe { &*(p as *const [u64; 4] as *const Output) } }
}

pub fn f(p: &mut [u64; 4]) {
    at__VeriFast_specialized(p, A(1));
    view__VeriFast_specialized_u16::<u8>(p);
    view__VeriFast_specialized_u32::<u8>(p);
    view__VeriFast_specialized_T::<u8>(p);
    S::<u8>::get__VeriFast_specialized(p);
}

fn main() { f(&mut [0; 4]); }
