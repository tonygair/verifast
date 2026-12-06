// The verified version has extra reborrows. They can only add undefined behavior, so they are skipped, also if the original's
// next command is a reborrow itself, of another kind or of another pointer.
pub fn g(_x: &u8, _y: &mut u8) {}

pub fn f(x: &u8, y: &mut u8) {
    g(x, y)
}

fn main() {}
