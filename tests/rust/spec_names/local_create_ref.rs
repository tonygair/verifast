// SOUNDNESS (G248): a function pointer in a local variable called `create_ref` was called for `&*p`.
/*@

fn_type diverges() = unsafe fn(x: *u8) -> *u8;
    req true;
    ens false;

@*/

unsafe fn f(p: *const u8, create_ref: unsafe fn(*const u8) -> *const u8) -> *const u8
//@ req [_]is_diverges(create_ref);
//@ ens false;
{
    let r = &*p; //~should_fail
    r as *const u8
}

fn main() {}
