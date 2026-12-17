// SOUNDNESS. As const_param_value_own_fix.rs, for a real fn (see G248).

unsafe fn int_of_const(type_id: *const u8) -> i32
//@ req true;
//@ ens result == 7;
//@ on_unwind_ens false;
{
    7
}

unsafe fn f<const N: usize>() -> usize
//@ req true;
//@ ens result == 7;
//@ on_unwind_ens false;
{
    N
}
