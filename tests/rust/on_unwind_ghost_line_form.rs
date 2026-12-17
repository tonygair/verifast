// Review C7 (fix round, Part C): `//@ on_unwind { .. }`, the line form. Before, it was taken for an ordinary ghost command
// and gave a bare "Parse error". Now an ordinary error that says to write it as a block comment directly after the call.
// (Run with a check of the reason.)

unsafe fn may_panic_plain()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
}

unsafe fn f()
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    may_panic_plain(); //@ on_unwind { assert true; }
}

fn main() {}
