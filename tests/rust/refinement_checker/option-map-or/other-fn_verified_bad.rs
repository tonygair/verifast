#[allow(non_snake_case)]
mod m {
    pub fn Err(x: u8) -> Result<u8, u8> {
        Ok(x)
    }
}

pub fn f(o: Option<u8>, d: Result<u8, u8>) -> Result<u8, u8> {
    match o {
        None => d,
        Some(v) => Err(v),
    }
}
