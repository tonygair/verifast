// An array whose element type has drop glue is not trivially droppable: a struct with a
// user-defined `own` and such a field still gets a drop proof obligation for it, which
// asks for the array's ownership (not yet expressible).

pub struct Inner {
    x: u8,
}

/*@

pred <Inner>.own(t, i) = true;

@*/

impl Drop for Inner {
    fn drop(&mut self) {}
}

pub struct Outer {
    k: u8,
    inners: [Inner; 2], //~should_fail
}

/*@

pred <Outer>.own(t, o) = true;

@*/
