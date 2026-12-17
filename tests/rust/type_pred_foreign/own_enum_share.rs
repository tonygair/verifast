// SOUNDNESS (G262). Not for the program's own enums either: VeriFast generates the proof obligations that justify a .share for structs only.
pub enum E { A, B }
/*@
pred G(k: lifetime_t, t: thread_id_t, l: *E) = false;
type_pred_def <E>.share = G; //~should_fail
lem boom(k: lifetime_t, t: thread_id_t, l: *E)
    nonghost_callers_only
    req full_borrow(k, <E>.full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
    ens false;
{
    produce_type_interp::<E>();
    share_full_borrow::<E>(k, t, l);
    open G(k, t, l);
}
@*/
unsafe fn f(x: E)
//@ req true;
//@ ens true;
{}
fn main() {}
