// SOUNDNESS (G262). See ref_share.rs.
//@ pred G(k: lifetime_t, t: thread_id_t, l: *std::option::Option<u8>) = false;
//@ type_pred_def <std::option::Option<u8> >.share = G; //~should_fail
fn main() {}
