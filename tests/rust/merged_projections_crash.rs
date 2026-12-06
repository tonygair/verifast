// The bound `G: Tr`, without an equality for `<G as Tr>::A`, is enough to give `<*const u8 as Tr>::A` two meanings (G133). Before G133,
// this verified without the line that should fail, and the program crashed: code(*const u8) is 1 and code(*mut u8) is 2, but for
// VeriFast these are the same.

pub trait Tr { type A: Code; }
impl Tr for *const u8 { type A = u8; }
impl Tr for *mut u8 { type A = u16; }

/*@
fix code_of<T>() -> i32 { if typeid(T) == typeid(u8) { 1 } else { 2 } }
@*/

pub trait Code {
    unsafe fn code() -> i32;
    //@ req true;
    //@ ens result == code_of::<Self>();
    //@ on_unwind_ens false;
}

impl Code for u8 {
    unsafe fn code() -> i32
    //@ req true;
    //@ ens result == code_of::<u8>();
    //@ on_unwind_ens false;
    { 1 }
}

impl Code for u16 {
    unsafe fn code() -> i32
    //@ req true;
    //@ ens result == code_of::<u16>();
    //@ on_unwind_ens false;
    { 2 }
}

unsafe fn code<G: Tr>() -> i32
//@ req true;
//@ ens result == code_of::< <G as Tr>::A>();
//@ on_unwind_ens false;
{ <G::A as Code>::code() }

// The same, with bounds from the fn's where-clauses
pub unsafe fn both<T>() where *const T: Tr, *mut T: Tr
//@ req true;
//@ ens true;
{
    let a = code::<*const T>(); //~should_fail
    let b = code::<*mut T>();
    if a != b { *(8 as *mut u8) = 1; }
}

fn main() {
    unsafe {
        let a = code::<*const u8>(); //~should_fail
        let b = code::<*mut u8>();
        if a != b { *(8 as *mut u8) = 1; }
    }
}
