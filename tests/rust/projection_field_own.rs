// verifast_options{skip_specless_fns}

// A user-defined own predicate on a generic struct whose field type is a projection: the generated
// S_drop obligation names the field type <T as Prim>::Storage, which must print (G47).

pub unsafe trait Prim: Sized + Copy {
    type Storage: Sized;
}

pub struct S<T: Prim> {
    v: core::cell::UnsafeCell<T::Storage>,
    not_send: core::marker::PhantomData<*mut u8>, // keeps S !Send, so only S_drop is generated
}

/*@

pred<T> <S<T>>.own(t, s) = < <T as Prim>::Storage >.own(t, s.v);

lem S_drop<T>()
    req S_own::<T>(?t, ?s);
    ens < <T as Prim>::Storage >.own(t, s.v);
{
    open S_own::<T>(t, s);
}

@*/

fn main() {}
