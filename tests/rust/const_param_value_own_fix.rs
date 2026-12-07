// SOUNDNESS. A crate's own int_of_const must not change what N means in a body: f::<0>() returns 0, not 7.

//@ fix int_of_const(type_id: *_) -> i32 { 7 }

unsafe fn f<const N: usize>() -> usize
//@ req true;
//@ ens result == 7;
//@ on_unwind_ens false;
{
    N
}
