// The temporary gets a name, in a block of its own. Must be accepted.
fn add(x: &mut u8) { *x += 1; }
pub unsafe fn f(a: *mut u8) {
    {
        let mut t = 3;
        add(&mut t);
    }
    unsafe { *a = 7; }
}
fn main() { let mut a = 0; unsafe { f(&raw mut a) }; println!("{a}"); }
