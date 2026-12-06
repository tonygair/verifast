// The variance obligation `S_own_mono` of a struct with a custom `.own` wraps every field in `upcast`. For fields of
// integer, char and byte-array type, the prelude lemmas `upcast_usize`, `upcast_u8`, `upcast_char` and
// `upcast_u8_array` say the upcast leaves the value unchanged. Shaped like core::str::pattern's CharSearcher.

pub struct S<'a> {
    s: &'a [u8],
    i: usize,
    c: char,
    b: u8,
    a: [u8; 4],
}

/*@

pred<'a> <S<'a>>.own(t, v) = v.i <= 4 &*& v.b == 1 &*& v.c == 'x' &*& take(1, Array_elems(v.a)) == [v.b];

lem S_own_mono<'a0, 'a1>()
    req S_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens S_own::<'a1>(t, S::<'a1> { s: v.s, i: upcast(v.i), c: upcast(v.c), b: upcast(v.b), a: upcast(v.a) });
{
    open <S<'a0>>.own(t, v);
    upcast_usize(v.i);
    upcast_char(v.c);
    upcast_u8(v.b);
    upcast_u8_array(v.a);
    close <S<'a1>>.own(t, S::<'a1> { s: v.s, i: upcast(v.i), c: upcast(v.c), b: upcast(v.b), a: upcast(v.a) });
}

// The lemmas are not auto lemmas, and they only apply to their own types: upcast of a struct value is not known.
lem struct_upcast_unknown<'a0, 'a1>(v: S<'a0>)
    req true;
    ens upcast::<S<'a0>, S<'a1>>(v) == v; //~should_fail
{
    upcast_usize(v.i);
}

@*/

pub struct T<'a> {
    s: &'a [u8],
    i: usize,
}

/*@

pred<'a> <T<'a>>.own(t, v) = v.i <= 4;

lem T_own_mono<'a0, 'a1>()
    req T_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens T_own::<'a1>(t, T::<'a1> { s: v.s, i: upcast(v.i) });
{
    open <T<'a0>>.own(t, v);
    // Wrong on purpose: without `upcast_usize`, the upcast of a usize is not known to be the value.
    assert upcast::<usize, usize>(v.i) == v.i; //~should_fail
    close <T<'a1>>.own(t, T::<'a1> { s: v.s, i: upcast(v.i) });
}

@*/

fn main() {}
