pub fn f() -> usize {
    let n;
    {
        struct S(u8);
    }
    {
        struct S(u64);
        n = std::mem::size_of::<S>();
    }
    n
}
