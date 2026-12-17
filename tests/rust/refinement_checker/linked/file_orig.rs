// The same crate in two files. They can have different native libraries inside: rustc does not count those for the crate's id and hash (G314).
pub fn f() -> u8 { one::get() }
