// BAD: the drop of `_a` saves its address. `_a` and `e` are alive at the same time, so their addresses differ: this returns false.
static mut G: *const D = std::ptr::null();
pub struct D(u8);
impl Drop for D { fn drop(&mut self) { unsafe { G = self; } } }
fn d(x: u8) -> D { D(x) }
fn get() -> *const D { unsafe { G } }
fn same(p: *const D, q: *const D) -> bool { p == q }
fn forget(x: D) { std::mem::forget(x) }
pub fn f() -> bool {
    let mut e;
    {
        let _a = d(1);
        e = d(2);
    }
    let r = same(get(), &raw mut e);
    forget(e);
    r
}
fn main() { println!("{}", f()); }
