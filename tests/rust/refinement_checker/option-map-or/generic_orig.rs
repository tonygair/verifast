// T can be a reference, so the call is not written out.
pub fn f<T>(o: Option<T>) -> Result<(), T> {
    o.map_or(Ok(()), Err)
}
