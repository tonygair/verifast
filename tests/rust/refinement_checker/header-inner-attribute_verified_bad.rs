#![allow(warnings)]
extern "C" { fn sym() -> u8; }
pub extern "C" fn p() -> u8 { #![export_name = "sym2"] 1 } pub extern "C" fn q() -> u8 { #![export_name = "sym"] 2 }
fn main() { println!("{}", unsafe { sym() }); }
