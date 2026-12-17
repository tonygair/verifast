// Where a predicate is used as a value, a pure function with its name comes first. Generated contracts use the predicates of the
// spec files that way, so these names cannot be used for pure functions, in any module (G248).
mod m {
    /*@

    pred_ctor char_share()(k: lifetime_t, t: thread_id_t, l: *char) = false; //~should_fail

    @*/
}

fn main() {}
