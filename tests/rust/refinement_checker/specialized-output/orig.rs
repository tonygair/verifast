fn print(n: usize) { println!("{}", n); }

trait Index { type Output; fn offset(self) -> usize; }
struct A(usize);
impl Index for A { type Output = u8; fn offset(self) -> usize { self.0 } }

fn at<I: Index<Output = Output>, Output>(p: &mut [u64; 4], index: I) -> &mut Output {
    let offset = index.offset();
    print(offset);
    unsafe { &mut *((p as *mut [u64; 4] as *mut u64).add(offset) as *mut Output) }
}

fn view<T, Output>(p: &mut [u64; 4]) -> &mut Output {
    print(std::mem::size_of::<T>());
    print(std::mem::size_of::<Output>());
    unsafe { &mut *(p as *mut [u64; 4] as *mut Output) }
}

struct S<T>(T);
impl S<u8> {
    fn get<Output>(p: &[u64; 4]) -> &Output { print(8); unsafe { &*(p as *const [u64; 4] as *const Output) } }
}
impl S<u16> {
    fn get<Output>(p: &[u64; 4]) -> &Output { print(16); unsafe { &*(p as *const [u64; 4] as *const Output) } }
}

pub fn f(p: &mut [u64; 4]) {
    at(p, A(1));
    view::<u8, u16>(p);
    view::<u8, u32>(p);
    view::<u8, u8>(p);
    S::<u8>::get::<u16>(p);
}

fn main() { f(&mut [0; 4]); }
