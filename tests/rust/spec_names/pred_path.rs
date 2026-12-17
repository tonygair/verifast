// SOUNDNESS (G229). A module in a file that is called .rsspec is still part of the crate.
#[path = "evil.rsspec"]
mod evil;
fn main() {}
