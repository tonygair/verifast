// SOUNDNESS (G248): VeriFast uses its constructor `returning` at each return. A fn at the root of the crate would take its place.
unsafe fn returning<T>(x: T) -> u8 //~should_fail
//@ req true;
//@ ens false;
//@ on_unwind_ens false;
{
    loop {
        //@ inv true;
    }
}

fn main() {}
