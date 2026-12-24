// The translator defines the share of a plain-shared enum E as the predicate E_share (see enum_share_read.rs). A program cannot
// give that predicate another body: it is a duplicate. This file must be refused.
pub enum E { A(u8), B }

/*@
pred E_share(k: lifetime_t, t: thread_id_t, l: *E) = true;

lem boom(k: lifetime_t, t: thread_id_t, l: *E)
    req true;
    ens [_](<E>.share)(k, t, l);
{
    close E_share(k, t, l);
    leak E_share(k, t, l);
}
@*/

unsafe fn mention(_: *const E)
//@ req true;
//@ ens true;
{}

fn main() {}
