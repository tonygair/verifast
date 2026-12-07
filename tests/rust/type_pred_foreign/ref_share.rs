// SOUNDNESS (G262). The spec files say what <T>.share means for every T, so a program cannot define it for a type that is not its own struct. With this
// definition, `boom` proved false from a full borrow.
/*@
pred_ctor F<'a>()(k: lifetime_t, t: thread_id_t, l: *&'a u8) = false;
type_pred_def for<'a> <&'a u8>.share = F::<'a>; //~should_fail
lem boom(k: lifetime_t, t: thread_id_t, l: *&'static u8)
    nonghost_callers_only
    req full_borrow(k, <&'static u8>.full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
    ens false;
{
    produce_type_interp::<&'static u8>();
    share_full_borrow::<&'static u8>(k, t, l);
    open F::<'static>()(k, t, l);
}
@*/
fn main() {}
