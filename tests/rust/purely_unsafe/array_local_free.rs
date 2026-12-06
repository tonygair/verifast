// A local array whose elements were written one by one (each write takes the element out of the
// local's `array_` chunk) can still be freed at the end of its scope; one whose element was given
// away cannot.

unsafe fn init() -> u8
//@ req true;
//@ ens true;
{
    let a = [7u8, 7u8, 7u8];
    0
}

unsafe fn nested_scope() -> u8
//@ req true;
//@ ens true;
{
    let mut x = 0;
    {
        let b = [3u16, 4u16];
        x = 1;
    }
    x
}

unsafe fn keep(p: *mut u8)
//@ req *p |-> _;
//@ ens true;
{
    //@ leak *p |-> _;
}

// The element at index 0 is given away, so the array cannot be freed.
unsafe fn give_away() -> u8
//@ req true;
//@ ens true;
{
    let mut a = [1u8, 2u8];
    keep(&raw mut a as *mut u8);
    0
} //~should_fail

fn main() {}
