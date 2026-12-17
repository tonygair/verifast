// SOUNDNESS (G386). The generated lemma S_upcast says what the upcast of a struct value is, field by field. It used to drop the length of most slice pointers,
// so values with different lengths had the same upcast. With points_to_downcast, `false` followed.

pub struct P { a: u8, b: u8 }

pub struct Tuples<'a> { x: &'a [(u8, u8)] }
pub struct Arrays<'a> { x: &'a [[u8; 2]] }
pub struct Refs<'a> { x: &'a [&'a u8] }
pub struct Structs<'a> { x: &'a [P] }
pub struct Raw<'a> { x: *const [(u8, u8)], y: &'a u8 }
pub struct Options<'a, T> { x: &'a [Option<T>] }
pub struct Nested<'a, T> { x: &'a [&'a [T]] }
pub struct RawParam<T> { x: *const [(T, u8)] }
pub struct ArrayParam<'a, T, const N: usize> { x: &'a [[T; N]] }
pub struct Thin<'a, T> { x: &'a (T, u8), y: *const P }

/*@

// The length can be used in `.own`.

pred<'a> <Tuples<'a>>.own(t, v) = v.x.len() == 3;
lem Tuples_own_mono<'a0, 'a1>()
    req Tuples_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Tuples_own::<'a1>(t, Tuples::<'a1> { x: v.x });
{ open Tuples_own::<'a0>(t, v); close Tuples_own::<'a1>(t, Tuples::<'a1> { x: v.x }); }

pred<'a> <Arrays<'a>>.own(t, v) = v.x.len() == 3;
lem Arrays_own_mono<'a0, 'a1>()
    req Arrays_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Arrays_own::<'a1>(t, Arrays::<'a1> { x: v.x });
{ open Arrays_own::<'a0>(t, v); close Arrays_own::<'a1>(t, Arrays::<'a1> { x: v.x }); }

pred<'a> <Refs<'a>>.own(t, v) = v.x.len() == 3;
lem Refs_own_mono<'a0, 'a1>()
    req Refs_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Refs_own::<'a1>(t, Refs::<'a1> { x: v.x });
{ open Refs_own::<'a0>(t, v); close Refs_own::<'a1>(t, Refs::<'a1> { x: v.x }); }

pred<'a> <Structs<'a>>.own(t, v) = v.x.len() == 3;
lem Structs_own_mono<'a0, 'a1>()
    req Structs_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Structs_own::<'a1>(t, Structs::<'a1> { x: v.x });
{ open Structs_own::<'a0>(t, v); close Structs_own::<'a1>(t, Structs::<'a1> { x: v.x }); }

pred<'a> <Raw<'a>>.own(t, v) = v.x.len() == 3;
lem Raw_own_mono<'a0, 'a1>()
    req Raw_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Raw_own::<'a1>(t, Raw::<'a1> { x: v.x, y: v.y as *_ });
{ open Raw_own::<'a0>(t, v); close Raw_own::<'a1>(t, Raw::<'a1> { x: v.x, y: v.y as *_ }); }

pred<'a, T> <Options<'a, T>>.own(t, v) = v.x.len() == 3;
lem Options_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Options_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Options_own::<'a1, T1>(t, Options::<'a1, T1> { x: v.x as *[std::option::Option<T1>] });
{ open Options_own::<'a0, T0>(t, v); close Options_own::<'a1, T1>(t, Options::<'a1, T1> { x: v.x as *[std::option::Option<T1>] }); }

pred<'a, T> <Nested<'a, T>>.own(t, v) = v.x.len() == 3;
lem Nested_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Nested_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Nested_own::<'a1, T1>(t, Nested::<'a1, T1> { x: v.x as *[&'a1 [T1]] });
{ open Nested_own::<'a0, T0>(t, v); close Nested_own::<'a1, T1>(t, Nested::<'a1, T1> { x: v.x as *[&'a1 [T1]] }); }

pred<T> <RawParam<T>>.own(t, v) = v.x.len() == 3;
lem RawParam_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& RawParam_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& RawParam_own::<T1>(t, RawParam::<T1> { x: v.x as *[(T1, u8)] });
{ open RawParam_own::<T0>(t, v); close RawParam_own::<T1>(t, RawParam::<T1> { x: v.x as *[(T1, u8)] }); }

pred<'a, T, N> <ArrayParam<'a, T, N>>.own(t, v) = v.x.len() == 3;
lem ArrayParam_own_mono<'a0, 'a1, T0, T1, N: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& ArrayParam_own::<'a0, T0, N>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& ArrayParam_own::<'a1, T1, N>(t, ArrayParam::<'a1, T1, N> { x: v.x as *[[T1; N]] });
{ open ArrayParam_own::<'a0, T0, N>(t, v); close ArrayParam_own::<'a1, T1, N>(t, ArrayParam::<'a1, T1, N> { x: v.x as *[[T1; N]] }); }

// Pointers to Sized types have nothing to lose: `as *_` is still fine.
pred<'a, T> <Thin<'a, T>>.own(t, v) = v.y as usize != 0;
lem Thin_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Thin_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Thin_own::<'a1, T1>(t, Thin::<'a1, T1> { x: v.x as *_, y: v.y as *_ });
{ open Thin_own::<'a0, T0>(t, v); close Thin_own::<'a1, T1>(t, Thin::<'a1, T1> { x: v.x as *_, y: v.y as *_ }); }

// S_upcast keeps the length.

lem ok_lens<'a0, 'a1, T0, T1, N>(a: Tuples<'a0>, b: Arrays<'a0>, c: Refs<'a0>, d: Structs<'a0>, e: Raw<'a0>, f: Options<'a0, T0>, g: Nested<'a0, T0>, h: RawParam<T0>, i: ArrayParam<'a0, T0, N>)
    req true;
    ens upcast::<Tuples<'a0>, Tuples<'a1>>(a).x.len() == a.x.len() &*&
        upcast::<Arrays<'a0>, Arrays<'a1>>(b).x.len() == b.x.len() &*&
        upcast::<Refs<'a0>, Refs<'a1>>(c).x.len() == c.x.len() &*&
        upcast::<Structs<'a0>, Structs<'a1>>(d).x.len() == d.x.len() &*&
        upcast::<Raw<'a0>, Raw<'a1>>(e).x.len() == e.x.len() &*&
        upcast::<Options<'a0, T0>, Options<'a1, T1>>(f).x.len() == f.x.len() &*&
        upcast::<Nested<'a0, T0>, Nested<'a1, T1>>(g).x.len() == g.x.len() &*&
        upcast::<RawParam<T0>, RawParam<T1>>(h).x.len() == h.x.len() &*&
        upcast::<ArrayParam<'a0, T0, N>, ArrayParam<'a1, T1, N>>(i).x.len() == i.x.len();
{
    Tuples_upcast::<'a0, 'a1>(a);
    Arrays_upcast::<'a0, 'a1>(b);
    Refs_upcast::<'a0, 'a1>(c);
    Structs_upcast::<'a0, 'a1>(d);
    Raw_upcast::<'a0, 'a1>(e);
    Options_upcast::<'a0, 'a1, T0, T1>(f);
    Nested_upcast::<'a0, 'a1, T0, T1>(g);
    RawParam_upcast::<T0, T1>(h);
    ArrayParam_upcast::<'a0, 'a1, T0, T1, N>(i);
}

// Two values with the same address and provenance, but maybe different lengths, do not have the same upcast.

lem bad_Tuples<'a0, 'a1>(v: Tuples<'a0>, w: Tuples<'a0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<Tuples<'a0>, Tuples<'a1>>(v) == upcast::<Tuples<'a0>, Tuples<'a1>>(w); //~should_fail
{ Tuples_upcast::<'a0, 'a1>(v); Tuples_upcast::<'a0, 'a1>(w); }

lem bad_Arrays<'a0, 'a1>(v: Arrays<'a0>, w: Arrays<'a0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<Arrays<'a0>, Arrays<'a1>>(v) == upcast::<Arrays<'a0>, Arrays<'a1>>(w); //~should_fail
{ Arrays_upcast::<'a0, 'a1>(v); Arrays_upcast::<'a0, 'a1>(w); }

lem bad_Refs<'a0, 'a1>(v: Refs<'a0>, w: Refs<'a0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<Refs<'a0>, Refs<'a1>>(v) == upcast::<Refs<'a0>, Refs<'a1>>(w); //~should_fail
{ Refs_upcast::<'a0, 'a1>(v); Refs_upcast::<'a0, 'a1>(w); }

lem bad_Structs<'a0, 'a1>(v: Structs<'a0>, w: Structs<'a0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<Structs<'a0>, Structs<'a1>>(v) == upcast::<Structs<'a0>, Structs<'a1>>(w); //~should_fail
{ Structs_upcast::<'a0, 'a1>(v); Structs_upcast::<'a0, 'a1>(w); }

lem bad_Raw<'a0, 'a1>(v: Raw<'a0>, w: Raw<'a0>)
    req v.x as *u8 == w.x as *u8 &*& v.y == w.y;
    ens upcast::<Raw<'a0>, Raw<'a1>>(v) == upcast::<Raw<'a0>, Raw<'a1>>(w); //~should_fail
{ Raw_upcast::<'a0, 'a1>(v); Raw_upcast::<'a0, 'a1>(w); }

lem bad_Options<'a0, 'a1, T0, T1>(v: Options<'a0, T0>, w: Options<'a0, T0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<Options<'a0, T0>, Options<'a1, T1>>(v) == upcast::<Options<'a0, T0>, Options<'a1, T1>>(w); //~should_fail
{ Options_upcast::<'a0, 'a1, T0, T1>(v); Options_upcast::<'a0, 'a1, T0, T1>(w); }

lem bad_Nested<'a0, 'a1, T0, T1>(v: Nested<'a0, T0>, w: Nested<'a0, T0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<Nested<'a0, T0>, Nested<'a1, T1>>(v) == upcast::<Nested<'a0, T0>, Nested<'a1, T1>>(w); //~should_fail
{ Nested_upcast::<'a0, 'a1, T0, T1>(v); Nested_upcast::<'a0, 'a1, T0, T1>(w); }

lem bad_RawParam<T0, T1>(v: RawParam<T0>, w: RawParam<T0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<RawParam<T0>, RawParam<T1>>(v) == upcast::<RawParam<T0>, RawParam<T1>>(w); //~should_fail
{ RawParam_upcast::<T0, T1>(v); RawParam_upcast::<T0, T1>(w); }

lem bad_ArrayParam<'a0, 'a1, T0, T1, N>(v: ArrayParam<'a0, T0, N>, w: ArrayParam<'a0, T0, N>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<ArrayParam<'a0, T0, N>, ArrayParam<'a1, T1, N>>(v) == upcast::<ArrayParam<'a0, T0, N>, ArrayParam<'a1, T1, N>>(w); //~should_fail
{ ArrayParam_upcast::<'a0, 'a1, T0, T1, N>(v); ArrayParam_upcast::<'a0, 'a1, T0, T1, N>(w); }

// For a thin pointer, they do.
lem ok_Thin<'a0, 'a1, T0, T1>(v: Thin<'a0, T0>, w: Thin<'a0, T0>)
    req v.x as *u8 == w.x as *u8 &*& v.y as *u8 == w.y as *u8;
    ens upcast::<Thin<'a0, T0>, Thin<'a1, T1>>(v) == upcast::<Thin<'a0, T0>, Thin<'a1, T1>>(w);
{ Thin_upcast::<'a0, 'a1, T0, T1>(v); Thin_upcast::<'a0, 'a1, T0, T1>(w); }

// The proof of `false`.
lem bad_false<'a0, 'a1>(p: *Tuples<'a0>)
    req is_subtype_of::<Tuples<'a0>, Tuples<'a1>>() == true &*& [?f](*p |-> ?v);
    ens false;
{
    let w = Tuples::<'a0> { x: ptr_unsize_array::<(u8, u8)>(v.x as pointer, v.x.len() + 1) as &'a0 [(u8, u8)] };
    assert w.x.len() == v.x.len() + 1;
    Tuples_upcast::<'a0, 'a1>(v);
    Tuples_upcast::<'a0, 'a1>(w);
    close [f/2]mk_points_to::<Tuples<'a0>>(p, v)();
    points_to_upcast::<Tuples<'a0>, Tuples<'a1>>(p);
    points_to_downcast::<Tuples<'a0>, Tuples<'a1>>(p, w); //~should_fail
}

// The same steps with the value itself.
lem ok_down<'a0, 'a1>(p: *Tuples<'a0>)
    req is_subtype_of::<Tuples<'a0>, Tuples<'a1>>() == true &*& [?f](*p |-> ?v);
    ens [f](*p |-> v);
{
    points_to_upcast::<Tuples<'a0>, Tuples<'a1>>(p);
    points_to_downcast::<Tuples<'a0>, Tuples<'a1>>(p, v);
}

@*/

fn main() {}
