// SOUNDNESS (G273). The thread occurs in <S>.own only inside a constructor pattern. S_send must be proven all the same.
pub struct S { a: u64 } //~should_fail
/*@
inductive tn = tn(thread_id_t, i32);
pred hid(x: tn) = match x { tn(t, n) => t == default_tid() };
pred <S>.own(t, s) = hid(tn(t, _));

lem all_threads_are_one(t1: thread_id_t)
    nonghost_callers_only
    req true;
    ens t1 == default_tid();
{
    close hid(tn(default_tid(), 0));
    close S_own(default_tid(), S { a: 0 });
    produce_type_interp::<S>();
    Send::send::<S>(default_tid(), t1, S { a: 0 });
    open S_own(t1, _);
    open hid(_);
    leak type_interp::<S>();
}
@*/
fn main() {}
