// SOUNDNESS. As const_param_value_own_fix.rs, inside a module.

mod m {
    //@ fix int_of_const(type_id: *_) -> i32 { 7 }

    pub unsafe fn f<const N: usize>() -> usize
    //@ req true;
    //@ ens result == 7;
    //@ on_unwind_ens false;
    {
        N
    }
}
