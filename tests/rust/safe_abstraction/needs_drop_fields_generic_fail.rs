// verifast_options{ignore_unwind_paths}

// Counterpart of needs_drop_fields.rs: a type parameter may have drop glue, so a field of type T still gives a
// `_drop` obligation, which is left unproved here and so fails.

pub struct Holder<T> { //~ should_fail
    v: T,
}

/*@

pred<T> <Holder<T>>.own(t, s) = true;

lem Holder_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& Holder_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& Holder_own::<T1>(t, Holder::<T1> { v: upcast(v.v) });
{
    open Holder_own::<T0>(t, v);
    close Holder_own::<T1>(t, Holder::<T1> { v: upcast(v.v) });
}

lem Holder_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& Holder_own::<T>(?t0, ?v) &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& Holder_own::<T>(t1, v);
{
    open Holder_own::<T>(t0, v);
    close Holder_own::<T>(t1, v);
}

@*/

fn main() {}
