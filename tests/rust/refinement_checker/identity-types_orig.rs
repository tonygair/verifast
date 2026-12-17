// SOUNDNESS (G322): the two types have the same path.
pub fn f() -> usize {
    let n;
    {
        struct S(u8);
        n = std::mem::size_of::<S>();
    }
    {
        struct S(u64);
    }
    n
}
