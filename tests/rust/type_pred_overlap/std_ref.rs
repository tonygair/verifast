// SOUNDNESS (G254). As std_raw_ptr.rs, with VeriFast's own definition of <&'a T>.own, and a particular lifetime.
/*@
pred B(t: thread_id_t, v: &'static u8) = false;
type_pred_def <&'static u8>.own = B; //~should_fail
@*/
fn main() {}
