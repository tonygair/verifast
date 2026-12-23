// Must fail (attack 2 on ch16-adapters, probe EV3, from p2_enum_variant.rs): since 7587a9b8 an Option place passes its address
// to the discriminant read (for the Option_Some lookup). An enum_variant chunk for the generic Option<T> must not answer the
// read: only non-generic enums answer from enum_variant, as before 7587a9b8.

#![allow(dead_code)]

unsafe fn ev_from_req(o: *const Option<&'static u8>) -> bool
//@ req [1/2]enum_variant::<std::option::Option<&'static u8>>(o, 1);
//@ ens [1/2]enum_variant::<std::option::Option<&'static u8>>(o, 1) &*& result == true;
{
    match *o { //~should_fail
        Some(_) => true,
        None => false,
    }
}

fn main() {}
