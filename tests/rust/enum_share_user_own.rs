// An enum for which the program defines .own is not plain-shared: its share stays abstract. This file must be refused,
// at the open below (or at the definition of the own, if VeriFast does not allow one for an enum).
pub enum E { A(u8), B }

/*@
pred my_own(t: thread_id_t, v: E) = true;
type_pred_def <E>.own = my_own;

lem read(k: lifetime_t, t: thread_id_t, l: *E)
    req [_](<E>.share)(k, t, l);
    ens true;
{
    open (<E>.share)(k, t, l);
}
@*/

unsafe fn mention(_: *const E)
//@ req true;
//@ ens true;
{}

fn main() {}
