// MUST BE REFUSED: a guard that writes the matched value through a raw pointer made before the match. In Rust this is
// undefined behaviour (the write is to memory that the guard's binding borrows, and the binding is read after it); VeriFast
// would give the binding the old value. VeriFast refuses it: a raw pointer to the matched variable is made in the function,
// so the guard's binding is not translated as a copy of the payload (and the payload's address cannot be taken).
unsafe fn write_in_guard(mut o: Option<u8>) -> u8
//@ req true;
//@ ens true;
{
    let p = &raw mut o;
    match o {
        Some(x) if { *p = Some(7); x == 7 } => 1,
        _ => 0,
    }
}

fn main() {}
