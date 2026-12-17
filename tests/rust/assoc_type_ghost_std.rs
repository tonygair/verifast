// SOUNDNESS (G410): VeriFast has no spec for this trait of std. Ghost code cannot say what its associated type is.
/*@
fix std::str::FromStr::Err_typeid<T>() -> *_ { typeid(u64) }
fix std::str::FromStr::Err_sized() -> bool;
@*/

fn size<T: std::str::FromStr>() {
    if std::mem::size_of::<<T as std::str::FromStr>::Err>() != 8 {
        //@ assert false;
    }
}

fn main() {
    size::<u8>();
}
