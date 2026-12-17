pub fn consts<const M: usize, const N: usize>(o: Option<u8>) -> Option<usize> {
    match o { None => None, Some(x) => Some(M) }
}
