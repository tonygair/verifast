// Unsizing coercions from a pointer or reference to an array `[T; N]` to one to the slice `[T]`: the result
// has the array's address and length N.

unsafe fn raw_len(a: *const [u8; 4]) -> usize
//@ req true;
//@ ens result == 4;
{
    let s: *const [u8] = a;
    s.len()
}

unsafe fn raw_base(a: *mut [u16; 3]) -> *mut u16
//@ req true;
//@ ens result == strip_pointer_metadata(a as pointer) as *u16;
{
    let s: *mut [u16] = a;
    s as *mut u16
}

unsafe fn mut_ref_len<'a>(a: &'a mut [u8; 4]) -> usize
//@ req true;
//@ ens result == 4;
{
    let s: &mut [u8] = a;
    s.len()
}

unsafe fn shared_ref_len<'a>(a: &'a [char; 2]) -> usize
//@ req true;
//@ ens result == 2;
{
    let s: &[char] = a;
    s.len()
}

// The length is the array's, not anything else.
unsafe fn raw_len_wrong(a: *const [u8; 4]) -> usize
//@ req true;
//@ ens result == 3; //~should_fail
{
    let s: *const [u8] = a;
    s.len()
}

fn main() {}
