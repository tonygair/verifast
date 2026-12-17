// Without closures or position: the address of a local of the loop body is used in the next iteration.
pub fn f(v: &[u8]) -> bool {
    let mut last: *const u8 = std::ptr::null();
    let s = &raw mut last;
    let mut i = 0;
    let mut y: u8;
    while i < v.len() {
        unsafe {
            let q = *s;
            if !q.is_null() && *q == 7 { return true }
            y = v[i];
            *s = &raw mut y;
        }
        i += 1;
    }
    false
}
fn main() { println!("{:?}", f(&[7, 1, 2])); }
