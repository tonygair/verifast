// The same, with a name for what is moved and for the reference. Must be accepted.
fn add(x: &mut Box<u8>) { **x += 1; }
fn take(x: Box<u8>) -> u8 { *x }
pub unsafe fn f(a: *mut u8) {
    {
        let mut b = Box::new(3);
        let p = &mut b;
        add(p);
        let c = b;
        let r = take(c);
        unsafe { *a = r; }
    }
    unsafe { *a += 1; }
}
fn main() { let mut a = 0; unsafe { f(&raw mut a) }; println!("{a}"); }
