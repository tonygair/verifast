// SOUNDNESS (G288): here `M` is the second const param.
pub fn consts<const N: usize, const M: usize>(o: Option<u8>) -> Option<usize> {
    o.map(|x| M)
}
