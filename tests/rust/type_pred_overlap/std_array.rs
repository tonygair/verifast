// SOUNDNESS (G254). As std_raw_ptr.rs, with VeriFast's own definition of <[T; N]>.own.
/*@
pred_ctor B<N>()(t: thread_id_t, v: [u8; N]) = false;
type_pred_def for<N> <[u8; N]>.own = B::<N>; //~should_fail
@*/
fn main() {}
