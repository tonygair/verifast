// verifast_options{ignore_unwind_paths}
// ATTACK A1d: as A1, but the false contract reaches undefined behaviour in safe code. f returns 1, so the
// unreachable_unchecked below runs. Verifies only if the directive gave the call f__alt's contract.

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

fn caller() {
    let x = alloc::f(); //~contract_f__alt
    if x != 2 {
        unsafe { std::hint::unreachable_unchecked() }
    }
}

fn main() {
    caller();
}
