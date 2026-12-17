fn print(n: usize) { println!("{}", n); }

trait Index { type Output; fn offset(self) -> usize; }
struct A(usize);
struct B(usize);
impl Index for A { type Output = u8; fn offset(self) -> usize { self.0 } }
impl Index for B { type Output = u8; fn offset(self) -> usize { self.0 + 1 } }

fn at<I: Index<Output = Output>, Output>(p: &mut [u64; 4], index: I) -> &mut Output {
    let offset = index.offset();
    print(offset);
    unsafe { &mut *((p as *mut [u64; 4] as *mut u64).add(offset) as *mut Output) }
}

fn at__VeriFast_specialized(p: &mut [u64; 4], index: B) -> &mut u8 {
    let offset = index.offset();
    print(offset);
    unsafe { &mut *((p as *mut [u64; 4] as *mut u64).add(offset) as *mut u8) }
}

pub fn f(p: &mut [u64; 4]) {
    at__VeriFast_specialized(p, B(1)); // Another index type with the same Output
}

fn main() { f(&mut [0; 4]); }
