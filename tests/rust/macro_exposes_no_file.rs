// The words `include`, `path` and `concat` in places where they are harmless

#[macro_export]
macro_rules! variable { ($include:expr, $path:path) => { if $include { $path::new() } else { $crate::variable!($include, $path) } } }

#[macro_export]
macro_rules! field { ($x:expr) => { { let path = $x.path; println!("{}", path); $x.include } } }

#[macro_export]
macro_rules! module { () => { std::path::Path::new("a") } }

#[macro_export]
macro_rules! message { ($x:ident) => { compile_error!(concat!("no ", stringify!($x))); } }

#[macro_export]
macro_rules! attributes { ($(#[$a:meta])* $f:ident) => { $(#[$a])* pub fn $f() {} } }

fn main() {}
