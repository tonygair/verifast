// SOUNDNESS (G316). Rust does not allow changing an immutable variable, also if the proof has the permission for it thanks to the label. See ok.rs.
#![allow(dead_code)]

pub struct P { a: u8, b: u8 }

unsafe fn param_field(/*@~mut@*/ d: P) -> u8
//@ req true;
//@ ens result == 8;
{
    //@ open_points_to(&d);
    let p = &raw const d.b as *mut u8; //~should_fail
    *p = 8;
    let x = d.b;
    //@ close_points_to(&d);
    x
}

fn main() {}
