// SOUNDNESS (G262, G121). As own_enum_share_safe_fn.rs, for a place that holds a `&'static [u8]`.

/*@
pred slice_ref_share(k: lifetime_t, t: thread_id_t, l: *&'static [u8]) = false;
type_pred_def <&'static [u8]>.share = slice_ref_share; //~should_fail
@*/

pub fn f<'a>(_e: &'a &'static [u8]) {
    //@ open [_]slice_ref_share(_, _, _);
    unsafe { std::hint::unreachable_unchecked(); }
}

fn main() {}
