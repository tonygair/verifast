// SOUNDNESS (G262). A plain enum of the crate has is_Freeze_default_share (see freeze_enum.rs), which is only right if its share is not one that the crate writes.
// A crate cannot write one. Here with `pred <E>.share`; own_enum_share.rs has the form with `type_pred_def`.
pub enum E { A(u8), B }

/*@
pred_ctor half(l: *E)(;) = [1/2](*l |-> ?v);

pred <E>.share(k, t, l) = [_]nonatomic_borrow(k, t, MaskTop, half(l)); //~should_fail
@*/

pub fn f<'a>(_e: &'a E) {}

fn main() {}
