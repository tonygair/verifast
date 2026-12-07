// SOUNDNESS (G262). See ref_share.rs. This one was for every type.
//@ pred_ctor G<T>()(t: thread_id_t, v: T) = false;
//@ type_pred_def for<T> <T>.own = G::<T>; //~should_fail
fn main() {}
