// `into` calls `B::from`, which writes to memory: it could be what `k` points to.
pub struct A(u32, *mut u32);
pub struct B(u32);
impl From<A> for B { fn from(a: A) -> B { unsafe { *a.1 = 40; } B(a.0) } }
pub fn f(r: Result<u32, *mut u32>, k: &u32) -> Result<u32, B> {
    let k = &*k;
    match r { Ok(x) => Ok(x), Err(p) => Err(A(*k, p).into()) }
}
fn main() {}
