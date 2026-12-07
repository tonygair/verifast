#![allow(dead_code, non_upper_case_globals)]

fn f() {}

// Only a fn can be a specialized copy. Other code can find this static by its symbol.
#[export_name = "some_symbol"]
static f__VeriFast_specialized_static: u8 = 1;

fn main() { f(); }
