// Constants with pointers inside, unchanged.
pub fn refref() -> &'static &'static u32 { &&1 }
pub fn strs() -> &'static [&'static str; 2] { &["ab", "cd"] }
pub fn deep() -> &'static [&'static (u8, &'static [u8; 2]); 2] { &[&(1, &[2, 3]), &(4, &[5, 6])] }
fn main() {}
