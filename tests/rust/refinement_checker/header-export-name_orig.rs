#![allow(warnings)]
extern "C" { fn sym() -> u8; }
#[export_name = "sym"] pub extern "C" fn p() -> u8 { 1 } pub extern "C" fn q() -> u8 { 2 }
fn main() { println!("{}", unsafe { sym() }); }
