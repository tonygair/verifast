// See three-limits-ghost_orig.rs.

pub fn bits(xs: &[u8]) -> u64 {
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    xs.iter() /*@ |it| assert true; @*/
        .fold(0, |a, &b| (1 << (b & 0x3f)) | a)
        /*@ on_unwind { end_lifetime(k); } @*/
    //@ end_lifetime(k);
}

pub fn twice(x: u8) -> u8 {
    //@ let k = begin_lifetime();
    //@ let_lft 'k = k;
    let y = id(x) /*@ |v| assert v == x; @*/;
    //@ end_lifetime(k);
    id(y) /*@ on_unwind { assert true; } @*/
}

fn id(x: u8) -> u8 {
    x
}
