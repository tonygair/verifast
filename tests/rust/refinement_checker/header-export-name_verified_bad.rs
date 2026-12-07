#![allow(warnings)]
extern "C" { fn sym() -> u8; }
#[export_name = "sym"] pub extern "C" fn q() -> u8 { let r = 2; r } pub extern "C" fn p() -> u8 { let r = 1; r }
fn main() { println!("{}", unsafe { sym() }); }
