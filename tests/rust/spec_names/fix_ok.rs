// Accepted, unlike fix_as_fn.rs: the function has a contract, or code uses the constructors of an enum (G420).

pub mod m {
    pub enum E { A(u8), B { x: u8 }, C }

    //@ fix get(x: u8) -> u8 { x }

    pub unsafe fn get(x: u8) -> u8
    //@ req true;
    //@ ens result == get(x);
    {
        x
    }
}

unsafe fn with_contract() -> u8
//@ req true;
//@ ens result == m::get(1);
{
    m::get(1)
}

unsafe fn ctors(i: u8) -> m::E
//@ req true;
//@ ens true;
{
    match i {
        0 => m::E::A(1),
        1 => m::E::B { x: 2 },
        _ => m::E::C,
    }
}

unsafe fn std_ctors(b: bool) -> Option<u8>
//@ req true;
//@ ens result == if b { std::option::Option::Some(1) } else { std::option::Option::None };
{
    if b { Some(1) } else { None }
}

fn main() {}
