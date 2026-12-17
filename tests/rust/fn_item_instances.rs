// SOUNDNESS (G367, G371): for VeriFast, all instances of a generic fn had the same type and the same address.
#![allow(dead_code, unreachable_code, unused_assignments)]

fn item<T>() -> usize { std::mem::size_of::<T>() }
fn arr<const N: usize>() -> usize { 0 }

pub trait Tr { fn tm() -> usize; }
impl Tr for u8 { fn tm() -> usize { 1 } }
impl Tr for u64 { fn tm() -> usize { 8 } }

/*@
pred token<t>(p: *t) = true;

lem make<t>(p: *t)
    req true;
    ens token::<t>(p);
{
    close token::<t>(p);
}

lem take<t>(p: *t)
    req token::<t>(p);
    ens true;
{
    open token::<t>(p);
}
@*/

unsafe fn types(stop: bool)
//@ req stop == true;
//@ ens true;
{
    let mut f = 8 as *const _;
    let mut g = 8 as *const _;
    //@ make(f);
    //@ take(g); //~should_fail
    if stop { return; }
    f = &item::<u8>;
    g = &item::<u64>;
}

unsafe fn types_const(stop: bool)
//@ req stop == true;
//@ ens true;
{
    let mut f = 8 as *const _;
    let mut g = 8 as *const _;
    //@ make(f);
    //@ take(g); //~should_fail
    if stop { return; }
    f = &arr::<1>;
    g = &arr::<2>;
}

unsafe fn types_trait(stop: bool)
//@ req stop == true;
//@ ens true;
{
    let mut f = 8 as *const _;
    let mut g = 8 as *const _;
    //@ make(f);
    //@ take(g); //~should_fail
    if stop { return; }
    f = &<u8 as Tr>::tm;
    g = &<u64 as Tr>::tm;
}

unsafe fn types_ok<T>(stop: bool)
//@ req stop == true;
//@ ens true;
{
    let mut f = 8 as *const _;
    let mut g = 8 as *const _;
    //@ make(f);
    //@ take(g);
    if stop { return; }
    f = &item::<T>;
    g = &item::<T>;
}

unsafe fn addresses() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let f: fn() -> usize = item::<u8>;
    let g: fn() -> usize = item::<u64>;
    f as *const () == g as *const ()
}

unsafe fn addresses_const() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let f: fn() -> usize = arr::<1>;
    let g: fn() -> usize = arr::<2>;
    f as *const () == g as *const ()
}

unsafe fn addresses_trait() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let f: fn() -> usize = <u8 as Tr>::tm;
    let g: fn() -> usize = <u64 as Tr>::tm;
    f as *const () == g as *const ()
}

// Rust does not promise that an instance has only one address.
unsafe fn addresses_one_instance() -> bool
//@ req true;
//@ ens result == true; //~should_fail
{
    let f: fn() -> usize = item::<u8>;
    let g: fn() -> usize = item::<u8>;
    f as *const () == g as *const ()
}

unsafe fn addresses_ok() -> bool
//@ req true;
//@ ens result == true;
{
    let f: fn() -> usize = item::<u8>;
    let g = f;
    f as *const () == g as *const ()
}

fn main() {}
