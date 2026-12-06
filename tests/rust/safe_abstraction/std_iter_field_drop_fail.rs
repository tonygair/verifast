// verifast_options{ignore_unwind_paths}

// G69 counterpart of std_iter_field_drop.rs: `str::Chars` and `str::CharIndices` have no drop glue
// (`core::mem::needs_drop` is false for both), but the new case does not widen beyond them. A struct with a user
// `.own` and a field whose type has drop glue (`Glue` implements `Drop`, so needs_drop is true) still gets its `_drop`
// obligation, which is left unproved here and so fails.

pub struct Glue {
    x: u8,
}

impl Drop for Glue {
    fn drop(&mut self) {}
}

pub struct WithGlue<'a> { //~ should_fail
    chars: core::str::Chars<'a>,
    glue: Glue,
}

/*@

pred<'a> <WithGlue<'a>>.own(t, s) = true;

lem WithGlue_own_mono<'a0, 'a1>()
    req WithGlue_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens WithGlue_own::<'a1>(t, WithGlue::<'a1> { chars: upcast(v.chars), glue: upcast(v.glue) });
{
    open WithGlue_own::<'a0>(t, v);
    close WithGlue_own::<'a1>(t, WithGlue::<'a1> { chars: upcast(v.chars), glue: upcast(v.glue) });
}

@*/

fn main() {}
