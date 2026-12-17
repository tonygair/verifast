fn print(n: usize) { println!("{}", n); }

pub struct S<T> { t: T }

impl<T> S<T> {
    fn each<R: Iterator<Item = usize>>(&mut self, range: R) {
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
    s.each(0..3);
    s.each(0..=3);
    s.other(0..3);
}

fn main() { f(0u8); }
