// See obligations_unsized.rs. Here the own predicate is true for references without metadata, and otherwise it is not covariant in 'a. But the struct is. So safe code
// could shorten 'a for a Gu<'a, 'c, [u8]>, and then take it that 'a outlives 'c.
use std::marker::PhantomData;

pub struct Gu<'a, 'c, T: ?Sized> { x: &'a T, c: PhantomData<*mut &'c u8> }

/*@

pred<'a, 'c, T> <Gu<'a, 'c, T>>.own(t, v) = (v.x as pointer).metadata == pointer_metadata_none || lifetime_inclusion('c, 'a);

lem Gu_own_mono<'a0, 'a1, 'c, T0: ?Sized, T1: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Gu_own::<'a0, 'c, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Gu_own::<'a1, 'c, T1>(t, Gu::<'a1, 'c, T1> { x: v.x as *T1 });
{
    open Gu_own::<'a0, 'c, T0>(t, v);
    let x = v.x as *T1;
    assert (x as pointer).metadata == pointer_metadata_none || lifetime_inclusion('c, 'a1); //~should_fail
    close Gu_own::<'a1, 'c, T1>(t, Gu::<'a1, 'c, T1> { x: v.x as *T1 });
}

@*/

fn main() {}
