// T5, Approved 2026-12-15. Refused: an `on_unwind` block whose only call on the next line is one that VeriFast evaluates itself (here
// `<*mut T>::cast`): it has no unwinding branch. Run both ways.

unsafe fn f(p: *mut i32) -> *mut u8
//@ req true;
//@ ens true;
{
    //@ on_unwind { } //~should_fail
    let q = p.cast::<u8>();
    q
}

fn main() {}
