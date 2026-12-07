// SOUNDNESS (G283). The default own and share of a struct with public fields are those of the fields. With an explicit impl of Send or Sync, the
// compiler does not check the fields, so W_send or W_sync is needed. Here it can be proved, because of the bounds of the impl.
#![allow(dead_code)]

pub struct W<T> { pub v: T }
unsafe impl<T: Send> Send for W<T> {}
unsafe impl<T: Sync> Sync for W<T> {}

/*@
lem W_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(W<T>)) == true &*& W_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& W_own::<T>(t1, v);
{
    open W_own::<T>(t0, v);
    Send::send(t0, t1, v.v);
    close W_own::<T>(t1, v);
}

lem W_sync<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(W<T>)) == true &*& [_]W_share::<T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]W_share::<T>(k, t1, l);
{
    open W_share::<T>(k, t0, l);
    Sync::sync(k, t0, t1, &(*l).v);
    close W_share::<T>(k, t1, l);
    leak W_share::<T>(k, t1, l);
}
@*/

// Nothing to prove: the compiler decides.
pub struct Auto<T> { pub v: T }

// Nothing to prove: the default own is false, and the default share is true.
pub struct Private { p: *mut u8 }
unsafe impl Send for Private {}
unsafe impl Sync for Private {}

fn main() {}
