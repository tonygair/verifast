// The words `include`, `path` and `concat` in places where they are harmless

#[macro_export]
macro_rules! variable { ($include:expr, $path:path) => { if $include { $path::new() } else { $crate::variable!($include, $path) } } }

// Not `println!("{}", path)`: where the macro is used, `println` can be another macro, which takes the word apart (G348). See macro_exposes_std_name.rs.
#[macro_export]
macro_rules! field { ($x:expr) => { { let p = $x.path; println!("{}", p); $x.include } } }

#[macro_export]
macro_rules! module { () => { std::path::Path::new("a") } }

// Not inside `compile_error!(..)`, for the same reason
#[macro_export]
macro_rules! message { ($x:ident) => { concat!("no ", stringify!($x)) } }

#[macro_export]
macro_rules! attributes { ($(#[$a:meta])* $f:ident) => { $(#[$a])* pub fn $f() {} } }

fn main() {}
