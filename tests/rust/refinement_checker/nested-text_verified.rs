unsafe fn len() -> u8 { 3 }
fn print(n: u8) { println!("{}", n); }

pub fn f() {
    struct Guard { n: u8 }
    // Only comments and the body of the nested function differ.
    impl Drop for Guard {
        fn drop(&mut self) {
            let len = unsafe { len() };
            print(self.n & len);
        }
    }
    let _guard = Guard { n: 1 };
    print(0);
}

fn main() { f(); }
