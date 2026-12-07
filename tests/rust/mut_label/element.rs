// SOUNDNESS (G316). Rust does not allow changing an immutable variable, also if the proof has the permission for it thanks to the label. See ok.rs.
#![allow(dead_code)]

unsafe fn element() -> u8
//@ req true;
//@ ens result == 8;
{
    let /*@~mut@*/ d: [u8; 2] = [7, 7];
    let p = &raw const d[1] as *mut u8; //~should_fail
    *p = 8;
    d[1]
}

fn main() {}
