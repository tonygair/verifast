// A struct with a user-defined `own` whose fields include arrays of trivially droppable
// elements needs no drop lemma for those fields: an array has drop glue only if its element
// type has drop glue. Fields that do have drop glue are still asked for.

pub struct Encoded {
    len: u8,
    bytes: [u8; 4],
}

/*@

pred <Encoded>.own(t, e) = e.len <= 4;

@*/

pub struct Chars2 {
    n: usize,
    cs: [char; 2],
}

/*@

pred <Chars2>.own(t, c) = c.n <= 2;

@*/

pub struct Nested {
    rows: [[u8; 2]; 3],
    k: u8,
}

/*@

pred <Nested>.own(t, n) = n.k < 3;

@*/

pub struct Inner {
    x: u8,
}

/*@

pred <Inner>.own(t, i) = i.x == 1;

@*/

// The array field is exempt, the `Inner` field is not: the drop lemma must still produce
// `Inner_own`, and a lemma that does not is rejected.
pub struct Mixed {
    bytes: [u8; 4],
    inner: Inner,
}

/*@

pred <Mixed>.own(t, m) = true;

lem Mixed_drop()
    req Mixed_own(?t, ?m);
    ens Inner_own(t, m.inner); //~should_fail
{
    open Mixed_own(t, m);
}

@*/
