// The unsized type `str` itself, rather than `&str`: here as the pointee of a raw pointer, and as a
// generic argument.

unsafe fn id_ptr(p: *const str) -> *const str
//@ req true;
//@ ens result == p;
{
    p
}

unsafe fn ref_to_ptr<'a>(s: &'a str) -> *const str
//@ req true;
//@ ens result == s as *const str &*& result as *u8 == s as *u8;
{
    s as *const str
}

unsafe fn generic_ptr<T: ?Sized>(p: *const T) -> *const T
//@ req true;
//@ ens result == p;
{
    p
}

unsafe fn call_generic(p: *const str) -> *const str
//@ req true;
//@ ens result == p;
{
    generic_ptr::<str>(p)
}

unsafe fn ref_to_ptr_wrong<'a>(s: &'a str) -> *const str
//@ req true;
//@ ens result as *u8 == s as *u8 + 1; //~should_fail
{
    s as *const str
}

fn main() {}
