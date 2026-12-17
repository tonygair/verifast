pub fn f(x: &u8) -> *const [u8; 100] {
    let y = &*x;
    let p = y as *const u8 as *const [u8; 100];
    p
}

fn main() {}
