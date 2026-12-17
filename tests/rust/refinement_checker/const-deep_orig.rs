pub fn deep() -> &'static [&'static (u8, &'static [u8; 2]); 2] { &[&(1, &[2, 3]), &(4, &[5, 6])] }
fn main() { println!("{:?}", deep()); }
