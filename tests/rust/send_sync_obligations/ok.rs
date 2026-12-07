// The same two ways to write <S>.own, with the obligation proven.
pub struct A { x: u32 }
pub struct B { x: u32 }
pub struct C { x: u32 }
/*@
pred A_own(t: thread_id_t, s: A) = s.x < 10;
type_pred_def <A>.own = A_own;
lem A_send(t1: thread_id_t)
    req A_own(?t0, ?v);
    ens A_own(t1, v);
{ open A_own(t0, v); close A_own(t1, v); }

inductive tn = tn(thread_id_t, i32);
pred hid(x: tn) = match x { tn(t, n) => n < 10 };
pred <B>.own(t, s) = hid(tn(t, _));
lem B_send(t1: thread_id_t)
    req B_own(?t0, ?v);
    ens B_own(t1, v);
{ open B_own(t0, v); open hid(tn(t0, ?n)); close hid(tn(t1, n)); close B_own(t1, v); }

// No thread in a constructor pattern: no obligation.
pred no_thread(x: pair<i32, i32>) = true;
pred <C>.own(t, s) = no_thread(pair(0, _));
@*/
fn main() {}
