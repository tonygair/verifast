// With `-extern_spec std=extern_spec_uses_std.rsspec`: a spec in such a file can use the types in VeriFast's own std specs, here Option.

unsafe fn zero() -> u16
//@ req true;
//@ ens result == 0;
//@ on_unwind_ens false;
{
    match 0u16.checked_neg() {
        Some(r) => r,
        None => 1,
    }
}

unsafe fn other(x: u16) -> bool
//@ req x != 0;
//@ ens result == true;
//@ on_unwind_ens false;
{
    match x.checked_neg() {
        Some(_) => false,
        None => true,
    }
}

// Both of VeriFast's own specs and the file's are there.
unsafe fn both(x: u16, y: usize) -> bool
//@ req x == 0 &*& y < 3;
//@ ens result == true;
//@ on_unwind_ens false;
{
    match (x.checked_neg(), y.checked_sub(3)) {
        (Some(_), None) => true,
        _ => false,
    }
}

unsafe fn wrong(x: u16) -> bool
//@ req true;
//@ ens result == true; //~should_fail
//@ on_unwind_ens false;
{
    match x.checked_neg() {
        Some(_) => false,
        None => true,
    }
}

fn main() {}
