#![allow(warnings)]
extern "C" { fn sym() -> u8; }
#[export_name = "sym"] pub extern "C" fn w__VeriFast_wrapper() -> u8 { 2 } pub extern "C" fn p() -> u8 { 1 }
fn main() { println!("{}", unsafe { sym() }); }
