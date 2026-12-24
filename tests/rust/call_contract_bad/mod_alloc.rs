// verifast_options{ignore_unwind_paths}
// ATTACK A1: a crate module named `alloc` (not refused by check_not_in_other_crate, which only knows std and extern headers).
// Its items' paths start with "alloc::", so is_spec_crate_path accepts them. f's body returns 1; f__alt (verified on its own) says 2.
// If this verifies, a call ran f but was checked against f__alt's contract.

mod alloc {
    pub fn f() -> i32
    //@ req true;
    //@ ens result == 1;
    {
        1
    }

    pub fn f__alt() -> i32
    //@ req true;
    //@ ens result == 2;
    {
        2
    }
}

fn caller() -> i32
//@ req true;
//@ ens result == 2;
{
    alloc::f() //~contract_f__alt
}

fn main() {}
