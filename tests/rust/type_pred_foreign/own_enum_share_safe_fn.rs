// SOUNDNESS (G262, G120). As own_enum_share.rs, but `false` comes from the generated contract of a safe fn: it has the share of *e.
pub enum E { A(u8), B }

/*@
pred E_share(k: lifetime_t, t: thread_id_t, l: *E) = false;
type_pred_def <E>.share = E_share; //~should_fail
@*/

pub fn f<'a>(e: &'a E) {
    //@ open [_]E_share(_, _, _);
    unsafe { std::hint::unreachable_unchecked(); }
}

fn main() {}
