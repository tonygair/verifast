// Accepted: foreign fns of this crate that verified code does not call, also with the names of spec items, next to verified code
// in which the translator uses its own helpers (reborrows of a &str, which use the prelude's reborrow_str_ref) and that calls
// std fns by their real specs.
#![allow(dead_code)]

unsafe extern "Rust" {
    fn reborrow_str_ref(x: &'static str) -> &'static str;
    fn std_transmute_u32_to_char_(x: u32) -> char;
}

unsafe extern "C" {
    fn my_c_fn(x: u8) -> u8;
}

fn pass(s: &'static str) -> &'static str
//@ req true;
//@ ens result == s;
{
    let t: &'static str = &*s;
    t
}

fn size_of_u8() -> usize
//@ req true;
//@ ens result == 1;
{
    std::mem::size_of::<u8>()
}

fn main() {}
