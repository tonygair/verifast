// Run with -ignore_unwind_paths -ignore_ref_creation -skip_specless_fns -allow_assume. An impl fn of a trait whose fn
// returns a generic associated type `Self::S<'a>`, with `type S<'a> = CS<'a>;`: the impl's header (whose return type
// rustc resolves to CS<'a>) matches the prototype it inherits from the trait fn, and the inherited contract's
// `<Self::S<'a>>.own(t, result)` is `<CS<'a>>.own(t, result)`.

pub struct CS<'a> {
    h: &'a u8,
    n: u8,
}

pub struct Other<'a> {
    h: &'a u8,
}

pub trait Pat: Sized {
    type S<'a>;
    fn into_s<'a>(self, h: &'a u8) -> Self::S<'a>;
}

impl Pat for u16 {
    type S<'a> = CS<'a>;
    fn into_s<'a>(self, h: &'a u8) -> Self::S<'a>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <CS<'a>>.own(t, result);
    {
        //@ assume(false);
        CS { h, n: 7 }
    }
}

pub trait Pat2: Sized {
    type S<'a>;
    fn into_s2<'a>(self, h: &'a u8) -> Self::S<'a>;
}

// The result is a CS<'a>, not an Other<'a>.
impl Pat2 for u32 {
    type S<'a> = CS<'a>;
    fn into_s2<'a>(self, h: &'a u8) -> Self::S<'a>
    //@ req thread_token(?t) &*& [?q]lifetime_token('a);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Other<'a>>.own(t, result); //~should_fail
    {
        //@ assume(false);
        CS { h, n: 7 }
    }
}

fn main() {}
