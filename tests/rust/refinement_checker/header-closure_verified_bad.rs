#![allow(warnings)]
#![feature(closure_track_caller, stmt_expr_attributes)]
pub fn go() -> u32 { let c = #[track_caller] || std::panic::Location::caller().line();
 c() }
fn main() { println!("{}", go()); }
