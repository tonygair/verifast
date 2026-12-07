// See variance_fat_pointers.rs. Here the pointee is a struct with an unsized last field, or an associated type that can be unsized.

pub struct Tail { n: u8, xs: [u8] }
pub struct W<T: ?Sized> { n: u8, w: T }
pub trait Tr { type A: ?Sized; }

pub struct S1<'a> { x: &'a Tail }
pub struct S2<'a> { x: &'a W<[u8]> }
pub struct S3<'a, T> { x: &'a W<[T]> }
pub struct S4<'a, T> { x: &'a W<T> }
pub struct S5<'a, U: Tr> { x: &'a U::A }
pub struct S6<'a, T: ?Sized> { x: &'a T }

/*@

pred<'a> <S1<'a>>.own(t, v) = true;
lem S1_own_mono<'a0, 'a1>()
    req S1_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens S1_own::<'a1>(t, S1::<'a1> { x: v.x });
{ open S1_own::<'a0>(t, v); close S1_own::<'a1>(t, S1::<'a1> { x: v.x }); }

pred<'a> <S2<'a>>.own(t, v) = true;
lem S2_own_mono<'a0, 'a1>()
    req S2_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens S2_own::<'a1>(t, S2::<'a1> { x: v.x });
{ open S2_own::<'a0>(t, v); close S2_own::<'a1>(t, S2::<'a1> { x: v.x }); }

pred<'a, T> <S3<'a, T>>.own(t, v) = true;
lem S3_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& S3_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& S3_own::<'a1, T1>(t, S3::<'a1, T1> { x: v.x as *W<[T1]> });
{ open S3_own::<'a0, T0>(t, v); close S3_own::<'a1, T1>(t, S3::<'a1, T1> { x: v.x as *W<[T1]> }); }

// W<T> is Sized here, so there is nothing to lose.
pred<'a, T> <S4<'a, T>>.own(t, v) = true;
lem S4_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& S4_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& S4_own::<'a1, T1>(t, S4::<'a1, T1> { x: v.x as *_ });
{ open S4_own::<'a0, T0>(t, v); close S4_own::<'a1, T1>(t, S4::<'a1, T1> { x: v.x as *_ }); }

pred<'a, U> <S5<'a, U>>.own(t, v) = true;
lem S5_own_mono<'a0, 'a1, U>()
    req type_interp::<U>() &*& S5_own::<'a0, U>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<U>() &*& S5_own::<'a1, U>(t, S5::<'a1, U> { x: v.x });
{ open S5_own::<'a0, U>(t, v); close S5_own::<'a1, U>(t, S5::<'a1, U> { x: v.x }); }

pred<'a, T> <S6<'a, T>>.own(t, v) = true;
lem S6_own_mono<'a0, 'a1, T0: ?Sized, T1: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& S6_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& S6_own::<'a1, T1>(t, S6::<'a1, T1> { x: v.x as *T1 });
{ open S6_own::<'a0, T0>(t, v); close S6_own::<'a1, T1>(t, S6::<'a1, T1> { x: v.x as *T1 }); }

lem bad_S1<'a0, 'a1>(v: S1<'a0>, w: S1<'a0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<S1<'a0>, S1<'a1>>(v) == upcast::<S1<'a0>, S1<'a1>>(w); //~should_fail
{ S1_upcast::<'a0, 'a1>(v); S1_upcast::<'a0, 'a1>(w); }

lem bad_S2<'a0, 'a1>(v: S2<'a0>, w: S2<'a0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<S2<'a0>, S2<'a1>>(v) == upcast::<S2<'a0>, S2<'a1>>(w); //~should_fail
{ S2_upcast::<'a0, 'a1>(v); S2_upcast::<'a0, 'a1>(w); }

lem bad_S3<'a0, 'a1, T0, T1>(v: S3<'a0, T0>, w: S3<'a0, T0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<S3<'a0, T0>, S3<'a1, T1>>(v) == upcast::<S3<'a0, T0>, S3<'a1, T1>>(w); //~should_fail
{ S3_upcast::<'a0, 'a1, T0, T1>(v); S3_upcast::<'a0, 'a1, T0, T1>(w); }

lem ok_S4<'a0, 'a1, T0, T1>(v: S4<'a0, T0>, w: S4<'a0, T0>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<S4<'a0, T0>, S4<'a1, T1>>(v) == upcast::<S4<'a0, T0>, S4<'a1, T1>>(w);
{ S4_upcast::<'a0, 'a1, T0, T1>(v); S4_upcast::<'a0, 'a1, T0, T1>(w); }

lem bad_S5<'a0, 'a1, U>(v: S5<'a0, U>, w: S5<'a0, U>)
    req v.x as *u8 == w.x as *u8;
    ens upcast::<S5<'a0, U>, S5<'a1, U>>(v) == upcast::<S5<'a0, U>, S5<'a1, U>>(w); //~should_fail
{ S5_upcast::<'a0, 'a1, U>(v); S5_upcast::<'a0, 'a1, U>(w); }

lem ok_S5<'a0, 'a1, U>(v: S5<'a0, U>, w: S5<'a0, U>)
    req v.x == w.x;
    ens upcast::<S5<'a0, U>, S5<'a1, U>>(v) == upcast::<S5<'a0, U>, S5<'a1, U>>(w);
{ S5_upcast::<'a0, 'a1, U>(v); S5_upcast::<'a0, 'a1, U>(w); }

// S6_upcast takes x to be a thin pointer, so it is only for Sized types.
lem bad_S6<'a0, 'a1>(v: S6<'a0, [u8]>)
    req true;
    ens true;
{
    S6_upcast::<'a0, 'a1, [u8], [u8]>(v); //~should_fail
}

@*/

fn main() {}
