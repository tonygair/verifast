// map_or drops the default if the option is Some. That can run code, so the call is not written out.
pub struct D;

impl Drop for D {
    fn drop(&mut self) {
        std::process::abort()
    }
}

pub fn f(o: Option<u8>, d: Result<D, u8>) -> Result<D, u8> {
    o.map_or(d, Err)
}
