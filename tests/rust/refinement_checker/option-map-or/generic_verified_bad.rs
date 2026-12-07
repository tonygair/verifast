pub fn f<T>(o: Option<T>) -> Result<(), T> {
    match o {
        None => Ok(()),
        Some(v) => Err(v),
    }
}
