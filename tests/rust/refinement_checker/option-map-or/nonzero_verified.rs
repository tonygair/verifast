use std::num::NonZero;

pub fn left(n: usize) -> Result<(), NonZero<usize>> {
    match NonZero::new(n) {
        None => Ok(()),
        Some(left) => Err(left),
    }
}
