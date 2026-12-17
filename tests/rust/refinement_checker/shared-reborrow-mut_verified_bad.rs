pub fn f(x: &mut u8) -> *const u8 {
    let p = x as *mut u8;
    p
}

fn main() {}
