// The extra reborrow is of another kind than the original's next one.
pub fn g(_x: &u8, _y: &mut u8) {}

pub fn f(x: &u8, y: &mut u8) {
    let x1 = unsafe { &*(x as *const u8) };
    g(x1, y)
}

fn main() {}
