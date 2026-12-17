#![allow(warnings)]
#![feature(closure_track_caller, stmt_expr_attributes)]
use std::panic::Location;
pub fn f() -> bool {
    let c =                 || Location::caller().column();
    let x = c(); let y =           c();
    x == y
}
fn main() { println!("{}", f()); }
