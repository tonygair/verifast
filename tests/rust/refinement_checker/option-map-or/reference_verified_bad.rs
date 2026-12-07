pub fn f<'a>(o: Option<&'a u8>) -> Result<(), &'a u8> {
    match o {
        None => Ok(()),
        Some(v) => Err(v),
    }
}
