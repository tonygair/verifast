// Must fail (the attack on 7587a9b8, probe O12, copied unchanged but for the mark), sequential: the Option_Some discriminant rule answers Some after the payload's bytes
// were overwritten with zeros. For Option<NonNull<u8>> (niche-optimized, no tag) all-zero bytes ARE None. So the second
// match below really takes the None arm at run time, and reaches unreachable_unchecked (undefined behaviour), while VeriFast
// proves that arm dead. Only std's own lemmas are used: open_points_to_Option_Some, to_u8s_, from_u8s_.

#![allow(dead_code)]

use std::ptr::NonNull;

unsafe fn zero_then_match(o: *mut Option<NonNull<u8>>) -> bool
//@ req *o |-> std::option::Option::Some(?v);
//@ ens result == true;
{
    //@ std::option::open_points_to_Option_Some(o);
    let x: &mut NonNull<u8> = match *o {
        Some(ref mut x) => x,
        None => std::hint::unreachable_unchecked(),
    };
    let px = x as *mut NonNull<u8>;
    //@ to_u8s_(px);
    let n = std::mem::size_of::<NonNull<u8>>();
    //@ div_rem_nonneg(px as usize, 1);
    std::ptr::write_bytes(px as *mut u8, 0, n);   // the Option's bytes are now all zero: None, in Rust's layout
    let r = match *o { //~should_fail
        Some(_) => true,
        None => std::hint::unreachable_unchecked(),
    };
    //@ leak std::option::Option_Some::<std::ptr::NonNull<u8>>(o) &*& (px as *u8)[..n] |-> ?zs;
    r
}

fn main() {}
