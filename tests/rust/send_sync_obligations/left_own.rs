// SOUNDNESS (G272). <S>.own depends on the thread and S is Send, so S_send must be proven, also if the body of <S>.own is in a separate predicate S_own.
pub struct S { a: u64 } //~should_fail
/*@
pred_ctor cell(p: *u32)() = *p |-> ?_;
pred S_own(t: thread_id_t, s: S) = [_]na_inv(t, MaskNshrSingle(s.a as *u32), cell(s.a as *u32));
type_pred_def <S>.own = S_own;

lem boom(a: u64, t1: thread_id_t, t2: thread_id_t)
    nonghost_callers_only
    req *(a as *u32) |-> ?_ &*& thread_token(t1) &*& thread_token(t2);
    ens false;
{
    let p = a as *u32;
    let m = MaskNshrSingle(p);
    close cell(p)();
    na_inv_new(t1, m, cell(p));
    close S_own(t1, S { a: a });
    produce_type_interp::<S>();
    Send::send::<S>(t1, t2, S { a: a });
    open S_own(t2, _);
    leak type_interp::<S>();
    open thread_token(t1);
    open thread_token(t2);
    open_na_inv(t1, m, cell(p));
    open_na_inv(t2, m, cell(p));
    open cell(p)();
    open cell(p)();
    merge_fractions points_to::<u32>(p, _);
    points_to_limits(p);
}
@*/
fn main() {}
