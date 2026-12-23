// MUST BE REFUSED: a guard that changes the matched value through its binding (a Cell, which `set` changes through a shared
// reference). The guard's binding is a copy of the payload's value, so only reads of that value are translated; passing the
// binding itself (here as `&self` of Cell::set) is refused.
use std::cell::Cell;

unsafe fn set_in_guard(o: Option<Cell<u8>>) -> u8
//@ req true;
//@ ens true;
{
    match o {
        Some(c) if { c.set(5); true } => c.get(),
        _ => 0,
    }
}

fn main() {}
