// SOUNDNESS (G262). See ref_share.rs.
//@ pred G(k: lifetime_t, t: thread_id_t, l: **u8) = false;
//@ type_pred_def <*u8>.share = G; //~should_fail
fn main() {}
