// `into` calls `B::from`, which writes nothing.
pub struct A(u32);
pub struct B(u32);
impl From<A> for B { fn from(a: A) -> B { B(a.0) } }
pub fn f(r: Result<u32, u32>, k: u32) -> Result<u32, B> {
    let k = &k;
    match r { Ok(x) => Ok(x), Err(_) => Err(A(*k).into()) }
}
fn main() {}
