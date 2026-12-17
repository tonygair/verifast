fn print(n: usize) { println!("{}", n); }

struct S<T> { t: T }

impl<T> S<T> {
    fn each<R: Iterator<Item = usize>>(&mut self, range: R) {
        for i in range {
            print(i);
        }
    }

    fn each__VeriFast_specialized_Range(&mut self, range: std::ops::Range<usize>) {
        for i in range {
            print(i);
        }
    }

    unsafe fn each__VeriFast_specialized_RangeInclusive(&mut self, range: std::ops::RangeInclusive<usize>) {
        for i in range {
            print(i);
        }
    }

    fn other<R: Iterator<Item = usize>>(&mut self, range: R) {
        for i in range {
            print(i & 1);
        }
    }
}

pub fn f<T>(t: T) {
    let mut s = S { t };
    s.each__VeriFast_specialized_Range(0..3);
    unsafe { s.each__VeriFast_specialized_RangeInclusive(0..=3); }
    s.each__VeriFast_specialized_Range(0..3);
}

fn main() { f(0u8); }
