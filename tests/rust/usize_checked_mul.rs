// verifast_options{allow_should_fail}

// `usize::checked_mul`

unsafe fn product(a: usize, b: usize) -> Option<usize>
//@ req true;
//@ ens match result { Option::None => a * b > usize::MAX, Option::Some(p) => p == a * b &*& p <= usize::MAX };
//@ on_unwind_ens false;
{
    a.checked_mul(b)
}

unsafe fn not_always_some(a: usize, b: usize) -> Option<usize>
//@ req true;
//@ ens result != std::option::Option::None; //~should_fail
//@ on_unwind_ens false;
{
    a.checked_mul(b)
}

unsafe fn consistent(a: usize, b: usize)
//@ req true;
//@ ens false; //~should_fail
//@ on_unwind_ens false;
{
    a.checked_mul(b);
}

fn main() {}
