// See obligations_unsized.rs. Here the proof is complete, but it is for Sized T only: for those, the own predicate is true, because the pointer has no metadata. For others it
// is not covariant in 'a. But the struct is. So safe code could shorten 'a for a Gu<'a, 'c, [u8]>, and then take it that 'a outlives 'c.
use std::marker::PhantomData;
use std::ptr::NonNull;

pub struct Gu<'a, 'c, T: ?Sized> { x: NonNull<T>, a: PhantomData<&'a u8>, c: PhantomData<*mut &'c u8> }

/*@

pred<'a, 'c, T> <Gu<'a, 'c, T>>.own(t, v) = (v.x.as_ptr() as pointer).metadata == pointer_metadata_none || lifetime_inclusion('c, 'a);

lem Gu_own_mono<'a0, 'a1, 'c, T0, T1>() //~should_fail
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Gu_own::<'a0, 'c, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Gu_own::<'a1, 'c, T1>(t, Gu::<'a1, 'c, T1> { x: upcast(v.x) });
{
    open Gu_own::<'a0, 'c, T0>(t, v);
    std::ptr::NonNull_Sized_as_ptr::<T1>(upcast(v.x));
    close Gu_own::<'a1, 'c, T1>(t, Gu::<'a1, 'c, T1> { x: upcast(v.x) });
}

@*/

fn main() {}
