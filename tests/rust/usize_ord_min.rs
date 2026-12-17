// verifast_options{allow_should_fail}

// `<usize as Ord>::min`

fn smaller(a: usize, b: usize) -> usize
//@ req true;
//@ ens result <= a &*& result <= b &*& result == a || result == b;
//@ on_unwind_ens false;
{
    a.min(b)
}

unsafe fn not_the_larger(a: usize, b: usize) -> usize
//@ req a < b;
//@ ens result == b; //~should_fail
//@ on_unwind_ens false;
{
    a.min(b)
}

fn main() {
    std::process::exit((smaller(3, 5) != 3) as i32);
}
