// SOUNDNESS (G316). Rust does not allow changing an immutable variable, also if the proof has the permission for it thanks to the label. See ok.rs.
#![allow(dead_code)]

macro_rules! raw { ($e:expr) => { &raw const $e }; } //~should_fail

unsafe fn by_macro() -> i32
//@ req true;
//@ ens result == 8;
{
    let /*@~mut@*/ d: i32 = 7;
    let p = raw!(d) as *mut i32;
    *p = 8;
    d
}

fn main() {}
