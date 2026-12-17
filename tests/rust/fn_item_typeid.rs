// SOUNDNESS (G367): item::<u8> and item::<u64> have different types, so nothing shows that values that contain them have the same size.
// The fn_type with the path of the fn item must not lend them its typeid.
#![allow(dead_code, unreachable_code)]

fn item<T>() {}

/*@
fn_type item() = unsafe fn();
    req true;
    ens true;

lem fn_type_has_typeid()
    req true;
    ens typeid(*item) == typeid(*item);
{
}
@*/

unsafe fn same_size() -> bool //~should_fail
//@ req true;
//@ ens result == true;
{
    let mut a = [None, None];
    let mut b = [None, None];
    let m = (&raw const a[1] as usize) - (&raw const a[0] as usize);
    let n = (&raw const b[1] as usize) - (&raw const b[0] as usize);
    return m == n;
    a[0] = Some(item::<u8>);
    b[0] = Some(item::<u64>);
}

fn main() {}
