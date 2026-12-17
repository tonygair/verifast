// SOUNDNESS (G254). As generic_ptr.rs, with VeriFast's own definition of <*T>.own.
/*@
pred B(t: thread_id_t, v: *u8) = false;
type_pred_def <*u8>.own = B; //~should_fail
@*/
fn main() {}
