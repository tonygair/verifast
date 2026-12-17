// SOUNDNESS (G262). See ref_share.rs.
//@ pred_ctor F<'a>()(t: thread_id_t, v: &'a u8) = false;
//@ type_pred_def for<'a> <&'a u8>.own = F::<'a>; //~should_fail
fn main() {}
