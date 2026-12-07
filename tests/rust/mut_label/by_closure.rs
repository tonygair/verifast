// SOUNDNESS (G316). Rust does not allow changing an immutable variable, also if the proof has the permission for it thanks to the label. See ok.rs.
// A closure that changes `*r` borrows r as if by `&mut r`.
#![allow(dead_code)]

unsafe fn by_closure() -> u8
//@ req true;
//@ ens true;
{
    let mut x = 1u8;
    let /*@~mut@*/ r = &mut x;
    let _c = || { *r = 2; }; //~should_fail
    0
}

fn main() {}
