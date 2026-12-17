// With `-extern_spec std=extern_spec_std_twice.rsspec`: refused, because a file cannot replace one of VeriFast's own std specs.

unsafe fn go(x: usize)
//@ req true;
//@ ens false;
//@ on_unwind_ens false;
{
    let _y = x.checked_sub(1);
}

fn main() {}
