pub struct D;

impl Drop for D {
    fn drop(&mut self) {
        std::process::abort()
    }
}

pub fn f(o: Option<u8>, d: Result<D, u8>) -> Result<D, u8> {
    match o {
        None => d,
        Some(v) => {
            std::mem::forget(d);
            Err(v)
        }
    }
}
