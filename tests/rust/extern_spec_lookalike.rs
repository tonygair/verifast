// SOUNDNESS (G227): with `-extern_spec foo=extern_spec_lookalike.rsspec`, which is for a crate foo, the fns of this crate's own
// module foo got the specs in that file, whatever they do.

mod foo { //~should_fail
    pub unsafe fn one() -> u8 { 2 }
}

unsafe fn go() -> u8
//@ req true;
//@ ens result == 1;
{
    foo::one()
}

fn main() {
    unsafe { go(); }
}
