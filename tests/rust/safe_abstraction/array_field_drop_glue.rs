// An array whose element type has drop glue is not trivially droppable: a struct with a
// user-defined `own` and such a field still gets a drop proof obligation for it, which
// asks for the array's ownership, `<[Inner; 2]>.own` (Array_own in prelude_core.rsspec).
// Without a drop lemma the struct is refused. (Before arrays had an ownership in the MIR
// translator, the obligation could not be expressed, and the field was refused for that reason.)
// See array_field_drop_glue_lemma.rs for a lemma that does not hold.

pub struct Inner {
    x: u8,
}

/*@

pred <Inner>.own(t, i) = true;

@*/

impl Drop for Inner {
    fn drop(&mut self) {}
}

pub struct Outer { //~should_fail
    k: u8,
    inners: [Inner; 2],
}

/*@

pred <Outer>.own(t, o) = true;

@*/
