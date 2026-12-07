// CORRECT: `b` is moved out before its block ends.
fn add(x: &mut Box<u8>) { **x += 1; }
fn take(x: Box<u8>) -> u8 { *x }
pub unsafe fn f(a: *mut u8) {
    {
        let mut b = Box::new(3);
        add(&mut b);
        let r = take(b);
        unsafe { *a = r; }
    }
    unsafe { *a += 1; }
}
fn main() { let mut a = 0; unsafe { f(&raw mut a) }; println!("{a}"); }
