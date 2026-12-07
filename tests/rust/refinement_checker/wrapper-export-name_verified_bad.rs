#![allow(warnings)]
extern "C" fn w__VeriFast_wrapper() -> i32 { #![unsafe(export_name = "getppid")] 42 }
pub fn f() -> u8 { 1 }
