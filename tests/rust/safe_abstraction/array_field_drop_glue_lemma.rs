// The drop lemma of a struct with an array field whose element type has drop glue must produce
// the array's ownership, `<[Inner; 2]>.own` (Array_own in prelude_core.rsspec: each element owned).
// A lemma that produces it from nothing is refused.

// Inner has drop glue (a Vec has), and its ownership is that of its Vec: not something to be had for free.
pub struct Inner {
    v: Vec<u8>,
}

pub struct Outer {
    k: u8,
    inners: [Inner; 2],
}

/*@

pred <Outer>.own(t, o) = true;

lem Outer_drop()
    req Outer_own(?t, ?o);
    ens <[Inner; 2]>.own(t, o.inners); //~should_fail
{
    open Outer_own(t, o);
}

@*/