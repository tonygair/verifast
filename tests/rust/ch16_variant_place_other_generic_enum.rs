// Ch16: only Option<T> gets the payload address of a generic enum's variant (Option_Some_0_ptr, see ch16_option_some_place.rs).
// For another generic enum it is still refused: "Taking the address of a field of a variant of a generic enum is not supported."

#![allow(dead_code)]

unsafe fn touch<T>(x: *mut T)
//@ req true;
//@ ens true;
{
}

unsafe fn ok_payload<T, E>(r: &mut Result<T, E>)
//@ req *r |-> ?v;
//@ ens *r |-> v;
{
    match *r {
        Ok(ref mut x) => unsafe { touch(x) },
        Err(_) => {}
    }
}

fn main() {}
