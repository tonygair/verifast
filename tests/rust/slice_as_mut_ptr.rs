// The spec of [T]::as_mut_ptr (G216): the address of the first element. It asks for the elements, and gives no more permission than the caller had.

unsafe fn set_first(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs &*& 0 < s.len() &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens array::<u8>(s as *u8, s.len(), _);
{
    let p = s.as_mut_ptr();
    //@ open array(p, _, _);
    *p = 1;
    //@ close array(p, s.len(), _);
}

// The slice's memory could be gone.
unsafe fn no_elements(s: &mut [u8])
//@ req 0 < s.len() &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens true;
{
    s.as_mut_ptr(); //~should_fail
}

unsafe fn elements_of_another_slice(s: &mut [u8], s1: &mut [u8])
//@ req (s1 as *u8)[..s1.len()] |-> ?vs &*& s.len() == s1.len() &*& 0 < s.len() &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s1 as *u8)[..s1.len()] |-> vs;
{
    s.as_mut_ptr(); //~should_fail
}

unsafe fn address_not_valid(s: &mut [u8])
//@ req (s as *u8)[..s.len()] |-> ?vs;
//@ ens (s as *u8)[..s.len()] |-> vs;
{
    s.as_mut_ptr(); //~should_fail
}

unsafe fn read_only(s: &mut [u8])
//@ req [1/2](s as *u8)[..s.len()] |-> ?vs &*& 0 < s.len() &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens [1/2]array::<u8>(s as *u8, s.len(), _);
{
    let p = s.as_mut_ptr();
    //@ open array(p, _, _);
    *p = 1; //~should_fail
    //@ close [1/2]array(p, s.len(), _);
}

unsafe fn not_the_second(s: &mut [u8]) -> *mut u8
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..s.len()] |-> vs &*& result == s as *u8 + 1; //~should_fail
{
    s.as_mut_ptr()
}

unsafe fn consistent(s: &mut [u8]) -> *mut u8
//@ req (s as *u8)[..s.len()] |-> ?vs &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true;
//@ ens (s as *u8)[..s.len()] |-> vs &*& false; //~should_fail
{
    s.as_mut_ptr()
}

fn main() {}
