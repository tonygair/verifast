unsafe fn len() -> u8 { 3 }
fn print(n: u8) { println!("{}", n); }

pub fn f() {
    struct Guard { n: u8 }
    impl Drop for Guard {
        fn drop(&mut self) {
            let len = unsafe { len() };
            print(self.n | len); // Another operator
        }
    }
    let _guard = Guard { n: 1 };
    print(0);
}

fn main() { f(); }
