// Attack 16 of the Part C plan: an `on_unwind` that is not directly after a call's `)` (here after the `;` of the call
// statement) is taken by no call. It is a hard error from the exporter, never silently dropped. (Run with `!verifast`.)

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
    may_panic_plain(); /*@ on_unwind { assert false; } @*/
    may_panic_plain();
}

fn main() {}
