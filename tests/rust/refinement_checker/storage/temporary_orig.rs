// CORRECT, with each of the two copies. The temporary `3` ends with its statement.
fn add(x: &mut u8) { *x += 1; }
pub unsafe fn f(a: *mut u8) {
    add(&mut 3);
    unsafe { *a = 7; }
}
fn main() { let mut a = 0; unsafe { f(&raw mut a) }; println!("{a}"); }
