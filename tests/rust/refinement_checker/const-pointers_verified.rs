// Constants with pointers inside, unchanged.
pub fn refref() -> &'static &'static u32 { let r = &&1; r }
pub fn strs() -> &'static [&'static str; 2] { let r = &["ab", "cd"]; r }
pub fn deep() -> &'static [&'static (u8, &'static [u8; 2]); 2] { let r = &[&(1, &[2, 3]), &(4, &[5, 6])]; r }
fn main() {}
