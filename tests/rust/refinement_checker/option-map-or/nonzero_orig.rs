use std::num::NonZero;

// The last line of core's Chars::advance_by
pub fn left(n: usize) -> Result<(), NonZero<usize>> {
    NonZero::new(n).map_or(Ok(()), Err)
}
