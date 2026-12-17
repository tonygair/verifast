// A reference to a bigger type: undefined behavior, which the other version does not have.
pub fn f(x: &u8) -> *const [u8; 100] {
    let y = &*x;
    let p = y as *const u8 as *const [u8; 100];
    let _r = unsafe { &*p };
    p
}

fn main() {}
