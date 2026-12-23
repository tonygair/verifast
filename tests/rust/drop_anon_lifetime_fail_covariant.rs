// Refused: T is covariant in C (no `&mut` around it), so in C_own_mono it has two names, T0 and T1, and the field `e` must be
// `upcast(v.e)`. A lemma that keeps `v.e` unchanged does not match the obligation (see drop_anon_lifetime.rs for an invariant T).

use std::mem::ManuallyDrop;

struct C<T> { e: ManuallyDrop<T> }

/*@

pred<T> <C<T>>.own(t, c) = <T>.own(t, c.e);

lem C_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& C_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& C_own::<T1>(t, C::<T1> { e: v.e });
{
    assume(false);
}

lem C_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& C_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& C_own::<T>(t1, v);
{
    open C_own::<T>(t0, v);
    Send::send::<T>(t0, t1, v.e);
    close C_own::<T>(t1, v);
}

@*/

fn main() {}
