// A shared reference made from a mutable one is not a no-op: it ends the mutable one's right to write.
pub fn f(x: &mut u8) -> *const u8 {
    let p = x as *mut u8;
    let _r = unsafe { &*p };
    p
}

fn main() {}
