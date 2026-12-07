// SOUNDNESS (G316). Rust does not allow changing an immutable variable, also if the proof has the permission for it thanks to the label. See ok.rs.
#![allow(dead_code)]

unsafe fn local() -> i32
//@ req true;
//@ ens result == 8;
{
    let /*@~mut@*/ d: i32 = 7;
    let p = &raw const d as *mut i32; //~should_fail
    *p = 8;
    d
}

fn main() {}
