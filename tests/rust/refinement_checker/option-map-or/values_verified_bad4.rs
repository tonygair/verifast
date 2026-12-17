pub fn f(o: Option<u8>, d: Result<u8, u8>, x: u8) -> Result<u8, u8> {
    match o {
        None => d,
        Some(_) => d, // The default in both cases
    }
}
