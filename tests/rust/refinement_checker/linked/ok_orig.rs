// Both crates are linked with one and then two. The verified crate has a `use` inside the fn.
pub fn f() -> u8 { one::get(); two::get() }
