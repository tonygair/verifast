// SOUNDNESS (G283). VeriFast has no proof obligations for a union.
pub union U { pub a: *mut u8, pub b: u64 }
unsafe impl Sync for U {} //~should_fail
fn main() {}
