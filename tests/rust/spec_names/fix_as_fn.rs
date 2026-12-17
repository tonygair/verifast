// SOUNDNESS (G420): a fixpoint function with the path of a real function that has no contract took the place of that function in code, and no
// precondition was checked.

/*@

fix std::hint::black_box<T>(x: T) -> T { default_value }

fix std::char::from_u32_unchecked(x: u32) -> char { 'a' }

@*/

pub mod m {
    pub unsafe fn get(x: u8) -> u8 { x }
    //@ fix get(x: u8) -> u8 { 7 }

    // The same for a constructor of a ghost type
    pub unsafe fn stop(x: u8) -> u8 { x }
    //@ inductive Ghost = stop(u8);
}

unsafe fn std_fn()
//@ req true;
//@ ens true;
{
    let same = std::hint::black_box(1u8) == std::hint::black_box(2u8); //~should_fail
    std::hint::assert_unchecked(same)
}

unsafe fn std_unsafe_fn()
//@ req true;
//@ ens true;
{
    let _c = std::char::from_u32_unchecked(0xD800); //~should_fail
}

unsafe fn own_fn() -> u8
//@ req true;
//@ ens result == 7;
{
    m::get(1) //~should_fail
}

unsafe fn ghost_ctor()
//@ req true;
//@ ens true;
{
    m::stop(1); //~should_fail
}

fn main() {}
