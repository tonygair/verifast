// A closure is not supported here, also if it does the same as the constructor.
pub fn f(o: Option<u8>, d: Result<u8, u8>) -> Result<u8, u8> {
    o.map_or(d, |v| Err(v))
}
