// map_or requires that the reference is valid. The match does not, so the call is not written out.
pub fn f<'a>(o: Option<&'a u8>) -> Result<(), &'a u8> {
    o.map_or(Ok(()), Err)
}
