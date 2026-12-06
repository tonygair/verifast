// verifast_options{skip_specless_fns}

// A function with a spec defined inside a macro: every instance must get (and be verified against)
// the spec, not only the first one.

macro_rules! def_get {
    ($name:ident, $t:ty, $v:expr) => {
        fn $name() -> $t
        //@ req true;
        //@ ens result == 7; //~should_fail
        {
            $v
        }
    };
}

def_get!(get_a, u8, 7);
def_get!(get_b, u16, 7);
def_get!(get_c, u32, 8);

fn main() {}
