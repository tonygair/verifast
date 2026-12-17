// Attack C04a (fix round, Part C): an `on_unwind` after `?`. The calls of `?` (`branch`, and on the error path
// `from_residual`) end there. Before, the exporter panicked ("more than one call has this span"); now it is the ordinary
// error for an `on_unwind` where more than one call ends. (Run with a check of the reason.)

/*@
pred Tok() = true;
@*/

unsafe fn mp() -> Option<i32>
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
{
    Some(1)
}

unsafe fn f() -> Option<i32>
//@ req true;
//@ ens true;
//@ on_unwind_ens Tok();
{
    let v = mp()? /*@ on_unwind { close Tok(); } @*/;
    Some(v)
}

fn main() {}
