// f's own result differs, without UB: the linked crate's allocator refuses more than 1 MiB. Only a type names the crate; there is no item.
pub fn f(v: &mut Vec<u8>) -> bool {
    let _x: [u8; std::mem::size_of::<dep::A>()] = [];
    v.try_reserve(2 << 20).is_ok()
}
