// A function item stored in a local of its own type (`FnDef`) and called through it, as core's `int_log10::usize` does
// (`let impl_fn = u64; impl_fn(...)`). Such a local holds the one value of its type, so the call is the direct call of the function,
// with its contract. A function item in a local passed for a generic parameter is still rejected, as when it is passed directly
// (fn_item_operand.rs).

unsafe fn twice(n: u8) -> u8
//@ req n < 100;
//@ ens result == 2 * n;
{
    2 * n
}

unsafe fn identity<T>(x: T) -> T
//@ req true;
//@ ens result == x;
{
    x
}

fn half(n: usize) -> usize {
    n / 2
}

unsafe fn call_through_local(n: u8) -> u8
//@ req n < 10;
//@ ens result == 2 * n;
{
    let f = twice;
    unsafe { f(n) }
}

unsafe fn call_through_two_locals(n: u8) -> u8
//@ req n < 10;
//@ ens result == 4 * n;
{
    let f = twice;
    let g = f;
    let m = unsafe { g(n) };
    unsafe { f(m) }
}

unsafe fn call_generic_through_local(n: u32) -> u32
//@ req true;
//@ ens result == n;
{
    let f = identity::<u32>;
    unsafe { f(n) }
}

// The contract of the function is checked at the call through the local: its precondition, and what it gives.
unsafe fn precondition_checked(n: u8) -> u8
//@ req n < 200;
//@ ens true;
{
    let f = twice;
    unsafe { f(n) } //~should_fail
}

unsafe fn postcondition_only_what_it_says(n: u8) -> u8
//@ req n < 10;
//@ ens result == 2 * n + 1; //~should_fail
{
    let f = twice;
    unsafe { f(n) }
}

#[cfg(target_pointer_width = "64")]
unsafe fn selected_by_cfg(n: u8) -> u8
//@ req n < 10;
//@ ens result == n;
{
    #[cfg(target_pointer_width = "32")]
    let f = twice;
    #[cfg(target_pointer_width = "64")]
    let f = identity::<u8>;
    unsafe { f(n) }
}

// Passed for a generic parameter: rejected as before.
fn pass_fn_item_local(o: Option<usize>) -> Option<usize> {
    let f = half;
    o.map(f) //~should_fail
}

fn main() {}
